/-
The cylinder state sum of a pointed category with trivial braiding.
-/
import Canon.CraneYetter.StateSpace
import Canon.Lemmas.CraneYetter.StatePointed
import Canon.Lemmas.CraneYetter.VecGTrivialBetti
import Canon.Lemmas.TensorCat.PointedHomBasis
import Canon.Lemmas.Triangulation.CylinderCocycles

/-!
# The cylinder of trivially braided graded vector spaces

For the pointed category of the trivial bicharacter on the additive group of a finite field `F`,
the states of a triangulation are its 2-cocycles, every symbol is `1`, and the entry of the state
sum of a cylinder between two states counts the cocycles of the cylinder between them.  So the
operator is a non-zero multiple of the relation “cohomologous”, whatever cylinder is used, and the
image has the dimension `|F| ^ b₂`.

## Main results

* `CraneYetter.rank_cylinderOperator_pointed_of_trivial`: the dimension of the image.
-/

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex AlgebraicTopology
open Module

noncomputable section

namespace CraneYetter

namespace TrivialBraiding

variable {F : Type} [Field F] {X : Type} [TopologicalSpace X]

/-- The ordered triangle of the image of a triangle is the image of the ordered triangle. -/
theorem mapTriangle_ordTriangleEquivSimplex {Y : Type} [TopologicalSpace Y]
    {T : TriangulationB X} {W : TriangulationB Y}
    (φ : Fin T.numVertices ↪o Fin W.numVertices)
    (hφ : ∀ s ∈ T.faces, s.map φ.toEmbedding ∈ W.faces) (q : T.Simplex 2) :
    mapTriangle φ hφ (ordTriangleEquivSimplex q) = ordTriangleEquivSimplex (q.map φ hφ) := by
  apply Subtype.ext
  change (φ (q.vertex 0), φ (q.vertex 1), φ (q.vertex 2)) =
    ((q.map φ hφ).vertex 0, (q.map φ hφ).vertex 1, (q.map φ hφ).vertex 2)
  simp only [TriangulationB.Simplex.map_vertex]

variable {k : Type} [Field k] (b : Bicharacter F k)

/-- The index sets of the bases by the morphisms of scalar `1`. -/
abbrev Index (p q r s : F) : Type :=
  PLift (((TensorCat.Pointed.mk p : TensorCat.Pointed b) ⊗ TensorCat.Pointed.mk q).deg =
    ((TensorCat.Pointed.mk r : TensorCat.Pointed b) ⊗ TensorCat.Pointed.mk s).deg)

/-- A balanced labelling is a cocycle. -/
theorem balanced_iff (T : TriangulationB X)
    (l : T.complex.toPreAbstractSimplicialComplex.OrdTriangle → F) :
    (∀ τ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron,
        l τ.face3 + l τ.face1 = l τ.face2 + l τ.face0) ↔
      TriangulationB.simplicialCoboundaryTwo F T (l ∘ ordTriangleEquivSimplex) = 0 := by
  rw [funext_iff, (ordTetrahedronEquiv (T := T)).symm.forall_congr_left]
  refine forall_congr' fun s => ?_
  rw [TriangulationB.simplicialCoboundaryTwo_apply, Fin.sum_univ_four, Pi.zero_apply]
  obtain ⟨h0, h1, h2, h3⟩ := face_ordTetrahedronEquiv s
  simp only [Equiv.symm_symm, h0, h1, h2, h3, Function.comp_apply]
  simp
  constructor <;> intro h <;> linear_combination (-1 : F) * h

/-- States with the same labels are equal. -/
theorem state_ext {Y : Type} [TopologicalSpace Y] {W : TriangulationB Y}
    {s s' : State W (Index b)} (h : s.1 = s'.1) : s = s' := by
  obtain ⟨l, i⟩ := s
  obtain ⟨l', i'⟩ := s'
  obtain rfl : l = l' := h
  exact congrArg (Sigma.mk l) (funext fun τ => Subsingleton.elim (α := PLift _) _ _)

/-- The states are the cocycles. -/
def stateEquiv (T : TriangulationB X) :
    State T (Index b) ≃ LinearMap.ker (TriangulationB.simplicialCoboundaryTwo F T) where
  toFun s := ⟨s.1 ∘ ordTriangleEquivSimplex,
    LinearMap.mem_ker.2 ((balanced_iff T s.1).1 fun τ => (s.2 τ).down)⟩
  invFun a := ⟨a.1 ∘ ordTriangleEquivSimplex.symm, fun τ => ⟨
    (balanced_iff T (a.1 ∘ ordTriangleEquivSimplex.symm)).2
      ((congrArg _ (funext fun q => congrArg a.1 (Equiv.symm_apply_apply _ q))).trans
        (LinearMap.mem_ker.1 a.2)) τ⟩⟩
  left_inv s := state_ext b (funext fun t => congrArg s.1 (Equiv.apply_symm_apply _ t))
  right_inv a := Subtype.ext (funext fun q => congrArg a.1 (Equiv.symm_apply_apply _ q))

variable [Finite F] [CharZero k]

/-- **The operator relates cohomologous states.** -/
theorem exists_cylinderOperator_eq (hb : ∀ x y, b.toFun x y = 1) {T : TriangulationB X}
    (Z : T.Cylinder) {o : T.Orientation 3} (ε : Z.Orientation o) :
    ∃ c : k, c ≠ 0 ∧ ∀ γ β,
      cylinderOperator k (TensorCat.Pointed.quadraticTwist b)
        (TensorCat.Pointed.mk : F → TensorCat.Pointed b)
        (fun p q r s => TensorCat.Pointed.homBasis
          (TensorCat.Pointed.mk p ⊗ TensorCat.Pointed.mk q)
          (TensorCat.Pointed.mk r ⊗ TensorCat.Pointed.mk s)) Z ε γ β =
        (open Classical in
          if (stateEquiv b T γ).1 - (stateEquiv b T β).1 ∈
              LinearMap.range (TriangulationB.simplicialCoboundaryOne F T) then c else 0) := by
  classical
  let _ := Fintype.ofFinite F
  let W := Z.toTriangulationB
  let ι := Index b
  let θ := TensorCat.Pointed.quadraticTwist b
  let B : ∀ p q r s, Module.Basis (ι p q r s) k _ := fun p q r s =>
    TensorCat.Pointed.homBasis
      ((TensorCat.Pointed.mk p : TensorCat.Pointed b) ⊗ TensorCat.Pointed.mk q)
      (TensorCat.Pointed.mk r ⊗ TensorCat.Pointed.mk s)
  have hsym : ∀ (s : State W ι) ξ (P : Prop) [Decidable P],
      IsInvariantValue.symbol k θ TensorCat.Pointed.mk
        (fun l τ => B (l τ.face3) (l τ.face1) (l τ.face2) (l τ.face0)) s.1 s.2 ξ P = 1 := by
    intro s ξ P _
    have hps : ∀ τ, IsInvariantValue.pointedScalar (ι := fun l τ =>
          ι (l τ.face3) (l τ.face1) (l τ.face2) (l τ.face0))
        (fun l τ => B (l τ.face3) (l τ.face1) (l τ.face2) (l τ.face0)) s.1 s.2 τ = 1 := fun τ =>
      Units.ext (TensorCat.Pointed.scalar_homBasis _ _ _)
    have hcross : IsInvariantValue.labelCrossing b s.1 ξ = 1 := by
      simp [IsInvariantValue.labelCrossing, hb]
    rw [IsInvariantValue.symbol_pointed (ι := fun l τ =>
      ι (l τ.face3) (l τ.face1) (l τ.face2) (l τ.face0)) _ s.1 s.2
      (TensorCat.Pointed.isRibbon_quadraticTwist b)
      (TensorCat.Pointed.ribbonScalarDim_quadraticTwist b)]
    simp [hps, hcross]
  let E : ℤ := ((W.numVertices : ℤ) - T.numVertices) -
    ((Nat.card W.complex.toPreAbstractSimplicialComplex.OrdEdge : ℤ) -
      Nat.card T.complex.toPreAbstractSimplicialComplex.OrdEdge)
  let R : LinearMap.ker (TriangulationB.simplicialCoboundaryTwo F W) →ₗ[F]
      (T.Simplex 2 → F) × (T.Simplex 2 → F) :=
    ((Z.topCochain 2).prod (Z.bottomCochain 2)) ∘ₗ Submodule.subtype _
  refine ⟨(Fintype.card F : k) ^ E * (Nat.card (LinearMap.ker R) : k),
    mul_ne_zero (zpow_ne_zero _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero))
      (Nat.cast_ne_zero.2 Nat.card_pos.ne'), fun γ β => ?_⟩
  have hfib : ∀ s : State W ι,
      (restrictState Z.top Z.top_mem s = γ ∧ restrictState Z.bottom Z.bottom_mem s = β) ↔
        R (stateEquiv b W s) = ((stateEquiv b T γ).1, (stateEquiv b T β).1) := by
    intro s
    have htop : (stateEquiv b T (restrictState Z.top Z.top_mem s)).1 =
        (R (stateEquiv b W s)).1 :=
      funext fun q => by
        show s.1 (mapTriangle Z.top Z.top_mem (ordTriangleEquivSimplex q)) = _
        rw [mapTriangle_ordTriangleEquivSimplex]
        rfl
    have hbot : (stateEquiv b T (restrictState Z.bottom Z.bottom_mem s)).1 =
        (R (stateEquiv b W s)).2 :=
      funext fun q => by
        show s.1 (mapTriangle Z.bottom Z.bottom_mem (ordTriangleEquivSimplex q)) = _
        rw [mapTriangle_ordTriangleEquivSimplex]
        rfl
    rw [Prod.ext_iff, ← htop, ← hbot, Subtype.val_inj, Subtype.val_inj,
      (stateEquiv b T).apply_eq_iff_eq, (stateEquiv b T).apply_eq_iff_eq]
  have hN : (Fintype.card {s : State W ι //
      restrictState Z.top Z.top_mem s = γ ∧ restrictState Z.bottom Z.bottom_mem s = β}) =
      if (stateEquiv b T γ).1 - (stateEquiv b T β).1 ∈
          LinearMap.range (TriangulationB.simplicialCoboundaryOne F T)
        then Nat.card (LinearMap.ker R) else 0 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr ((stateEquiv b W).subtypeEquiv
      (q := fun l => R l = ((stateEquiv b T γ).1, (stateEquiv b T β).1)) hfib)]
    split_ifs with h
    · obtain ⟨l, hl, hlt, hlb⟩ :=
        Z.exists_cocycle_of_ends (LinearMap.mem_ker.1 (stateEquiv b T β).2) h
      let l₀ : LinearMap.ker (TriangulationB.simplicialCoboundaryTwo F W) :=
        ⟨l, LinearMap.mem_ker.2 hl⟩
      have hl₀ : R l₀ = ((stateEquiv b T γ).1, (stateEquiv b T β).1) := Prod.ext hlt hlb
      refine Nat.card_congr
        { toFun := fun x => ⟨x.1 - l₀, by rw [LinearMap.mem_ker, map_sub, x.2, hl₀, sub_self]⟩
          invFun := fun x => ⟨x.1 + l₀, by rw [map_add, LinearMap.mem_ker.1 x.2, zero_add, hl₀]⟩
          left_inv := fun x => Subtype.ext (sub_add_cancel _ _)
          right_inv := fun x => Subtype.ext (add_sub_cancel_right _ _) }
    · have : IsEmpty {l // R l = ((stateEquiv b T γ).1, (stateEquiv b T β).1)} := by
        refine ⟨fun x => h ?_⟩
        have ht : Z.topCochain 2 x.1.1 = (stateEquiv b T γ).1 := congrArg Prod.fst x.2
        have hb : Z.bottomCochain 2 x.1.1 = (stateEquiv b T β).1 := congrArg Prod.snd x.2
        simp only [← ht, ← hb]
        exact Z.sub_mem_range_simplicialCoboundaryOne (LinearMap.mem_ker.1 x.1.2)
      exact Nat.card_of_isEmpty
  simp only [cylinderOperator, Matrix.of_apply, TensorCat.Pointed.ribbonScalarDim_quadraticTwist,
    ite_self, finprod_one, one_mul, one_pow]
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  have hsum : ∑ s : State W ι, (if restrictState Z.top Z.top_mem s = γ ∧
        restrictState Z.bottom Z.bottom_mem s = β
      then ∏ᶠ ξ : W.complex.toPreAbstractSimplicialComplex.OrdFourSimplex,
        IsInvariantValue.symbol k θ TensorCat.Pointed.mk
          (fun l τ => B (l τ.face3) (l τ.face1) (l τ.face2) (l τ.face0)) s.1 s.2 ξ
          (∃ t : W.Simplex 4, (∀ i, t.vertex i = ξ.toFun i) ∧ ε.sign t = 1)
      else 0) = (Fintype.card {s : State W ι //
      restrictState Z.top Z.top_mem s = γ ∧ restrictState Z.bottom Z.bottom_mem s = β} : k) := by
    simp only [hsym, finprod_one]
    rw [Finset.sum_boole, Fintype.card_subtype]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  refine (congrArg ((Fintype.card F : k) ^ E * ·) hsum).trans ?_
  rw [hN, Nat.cast_ite, mul_ite, Nat.cast_zero, mul_zero]

end TrivialBraiding

open TrivialBraiding in
/-- **The cylinder of trivially braided graded vector spaces.** For the additive group of a finite
field `F`, the state sum of every triangulated cylinder over every triangulation of a space has the
rank `|F| ^ b₂`, for the second Betti number over `F`. -/
theorem rank_cylinderOperator_pointed_of_trivial {F : Type} [Field F] [Finite F] {k : Type}
    [Field k] [CharZero k] (b : Bicharacter F k) (hb : ∀ x y, b.toFun x y = 1) {X : Type}
    [TopologicalSpace X] {T : TriangulationB X} (Z : T.Cylinder) {o : T.Orientation 3}
    (ε : Z.Orientation o) :
    (cylinderOperator k (TensorCat.Pointed.quadraticTwist b) TensorCat.Pointed.mk
        (fun p q r s => TensorCat.Pointed.homBasis
          ((TensorCat.Pointed.mk p : TensorCat.Pointed b) ⊗ TensorCat.Pointed.mk q)
          (TensorCat.Pointed.mk r ⊗ TensorCat.Pointed.mk s)) Z ε).rank =
      Nat.card F ^ finrank F (((singularHomologyFunctor (ModuleCat.{0} F) 2).obj
        (ModuleCat.of F F)).obj (TopCat.of X)) := by
  classical
  obtain ⟨c, hc, hM⟩ := exists_cylinderOperator_eq b hb Z ε
  let Zc := LinearMap.ker (TriangulationB.simplicialCoboundaryTwo F T)
  let Bc := LinearMap.range (TriangulationB.simplicialCoboundaryOne F T)
  let Q := Zc ⧸ Bc.comap Zc.subtype
  let p : State T (Index b) → Q := fun γ => Submodule.Quotient.mk (stateEquiv b T γ)
  have hp : Function.Surjective p := fun x => by
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact ⟨(stateEquiv b T).symm a, congrArg _ (Equiv.apply_symm_apply _ a)⟩
  have hpM : ∀ γ β, cylinderOperator k (TensorCat.Pointed.quadraticTwist b)
      (TensorCat.Pointed.mk : F → TensorCat.Pointed b)
      (fun p q r s => TensorCat.Pointed.homBasis
        (TensorCat.Pointed.mk p ⊗ TensorCat.Pointed.mk q)
        (TensorCat.Pointed.mk r ⊗ TensorCat.Pointed.mk s)) Z ε γ β =
      if p γ = p β then c else 0 := fun γ β => by
    refine (hM γ β).trans (if_congr ?_ rfl rfl)
    exact (Submodule.Quotient.eq (Bc.comap Zc.subtype) (x := stateEquiv b T γ)
      (y := stateEquiv b T β)).symm
  have : Finite Q := Quotient.finite _
  let _ := Fintype.ofFinite Q
  have hrange : LinearMap.range (Matrix.mulVecLin (cylinderOperator k
      (TensorCat.Pointed.quadraticTwist b) (TensorCat.Pointed.mk : F → TensorCat.Pointed b)
      (fun p q r s => TensorCat.Pointed.homBasis
        (TensorCat.Pointed.mk p ⊗ TensorCat.Pointed.mk q)
        (TensorCat.Pointed.mk r ⊗ TensorCat.Pointed.mk s)) Z ε)) =
      LinearMap.range (LinearMap.funLeft k k p) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨v, rfl⟩
      refine ⟨fun x => ∑ β, if x = p β then c * v β else 0, funext fun γ => ?_⟩
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, hpM, LinearMap.funLeft_apply]
      exact Finset.sum_congr rfl fun β _ => by split_ifs with h <;> simp
    · rintro _ ⟨g, rfl⟩
      let sec := Function.surjInv hp
      refine ⟨fun β => if sec (p β) = β then c⁻¹ * g (p β) else 0, funext fun γ => ?_⟩
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, hpM, LinearMap.funLeft_apply]
      rw [Finset.sum_eq_single (sec (p γ))]
      · rw [Function.surjInv_eq hp, if_pos rfl, if_pos rfl, ← mul_assoc, mul_inv_cancel₀ hc,
          one_mul]
      · intro β _ hne
        by_cases h : p γ = p β
        · rw [if_pos h, if_neg fun h' => hne (by rw [h]; exact h'.symm), mul_zero]
        · simp [h]
      · simp
  rw [Matrix.rank, hrange,
    LinearMap.finrank_range_of_inj (LinearMap.funLeft_injective_of_surjective k k p hp),
    Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card,
    Module.natCard_eq_pow_finrank (K := F) (V := Q)]
  congr 1
  have h1 := Submodule.finrank_quotient_add_finrank (Bc.comap Zc.subtype)
  have hle : Bc ≤ Zc := by
    rintro _ ⟨m, rfl⟩
    exact LinearMap.mem_ker.2 (TriangulationB.simplicialCoboundaryTwo_comp_one F T m)
  have h2 := (Submodule.comapSubtypeEquivOfLe hle).finrank_eq
  have h3 := TriangulationB.finrank_simplicialCocycles_two_eq F T
  change finrank F Zc = finrank F Bc + _ at h3
  change finrank F Q + _ = finrank F Zc at h1
  omega

end CraneYetter
