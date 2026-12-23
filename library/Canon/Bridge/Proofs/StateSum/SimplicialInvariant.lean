import Canon.Bridge.Proofs.StateSum.Category
import Canon.StateSum.Invariant.Proofs
import Canon.Other.Proofs.QuantumInvariant.StateSum.BarrettWestbury

/-!
# The state sum of Barrett and Westbury in the two parts of the library

An oriented singular manifold of the other part of the library whose simplices are ordered by a linear order
of the vertices is a complex of this library with a set of positively ordered tetrahedra. The two
simplicial invariants of a labelling agree, and so do the two state sums.

## Main results

* `Canon.OrientedSingularManifold.simplicialInvariant_eq_other`
* `Canon.OrientedSingularManifold.invariant_eq_other_stateSum`
-/

universe w v u t

open CategoryTheory MonoidalCategory PreAbstractSimplicialComplex

namespace Canon

variable {k : Type w} [Field k] {H H' : Type v} [AddCommGroup H] [Module k H] [AddCommGroup H']
  [Module k H'] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Pairing a vector with a member of the dual basis gives its coordinate. -/
theorem pairing_dualBasis_eq_repr (B : H →ₗ[k] H' →ₗ[k] k) (hB : Function.Bijective B.flip)
    (b : Module.Basis κ k H) (x : H) (j : κ) :
    B x (pairingDualBasis B hB b j) = b.repr x j := by
  have h := LinearMap.congr_fun ((LinearEquiv.ofBijective B.flip hB).apply_symm_apply
    (b.dualBasis j)) x
  rw [show b.repr x j = b.dualBasis j x from (Module.Basis.dualBasis_apply b j x).symm, ← h]
  rfl

/-- A basis and its dual basis under a pairing form a dual pair of families. -/
theorem isDualPair_pairingDualBasis (B : H →ₗ[k] H' →ₗ[k] k) (hB : Function.Bijective B.flip)
    (b : Module.Basis κ k H) : TensorNetwork.IsDualPair B b (pairingDualBasis B hB b) := by
  refine ⟨fun x => ?_, fun y => hB.1 (b.ext fun i => ?_)⟩
  · simp_rw [pairing_dualBasis_eq_repr B hB b]
    exact b.sum_repr x
  · simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      LinearMap.flip_apply, pairing_dualBasis_eq_repr, Module.Basis.repr_self,
      Finsupp.single_apply, mul_ite, mul_one, mul_zero]
    simp

namespace OrientedSingularManifold

variable {V : Type t} [LinearOrder V] [Fintype V] (T : OrientedSingularManifold V)

/-- The complex of an oriented singular manifold, its faces alone. -/
abbrev preComplex : PreAbstractSimplicialComplex V :=
  T.toAbstractSimplicialComplex.toPreAbstractSimplicialComplex

variable (hrel : ∀ v w : V, T.rel v w ↔ v < w ∧ {v, w} ∈ T.faces)

/-- The edges of a manifold ordered by its numbering are the ordered edges of its complex. -/
def ordEdgeEquiv : T.Simplex 1 ≃ T.preComplex.OrdEdge where
  toFun f := ⟨(f.1 0, f.1 1), ((hrel _ _).1 (f.2.1 0 1 (by decide))).1, by
    convert f.2.2 using 1
    ext x
    simp [Fin.exists_fin_two, eq_comm]⟩
  invFun p := ⟨![p.1.1, p.1.2], fun i j hij => by
      fin_cases i <;> fin_cases j <;>
        first | exact (hrel _ _).2 p.2 | exact absurd hij (by decide), by
    convert p.2.2 using 1
    ext x
    simp [Fin.exists_fin_two, eq_comm]⟩
  left_inv f := Subtype.ext (funext fun i => by fin_cases i <;> rfl)
  right_inv p := rfl

/-- The triangles of a manifold ordered by its numbering are the ordered triangles of its
complex. -/
def ordTriangleEquiv : T.Simplex 2 ≃ T.preComplex.OrdTriangle where
  toFun f := ⟨(f.1 0, f.1 1, f.1 2), ((hrel _ _).1 (f.2.1 0 1 (by decide))).1,
    ((hrel _ _).1 (f.2.1 1 2 (by decide))).1, by
    convert f.2.2 using 1
    ext x
    simp [Fin.exists_fin_succ, eq_comm]⟩
  invFun p := ⟨![p.1.1, p.1.2.1, p.1.2.2], fun i j hij => by
      have h := p.2
      fin_cases i <;> fin_cases j <;>
        first
        | exact absurd hij (by decide)
        | exact (hrel _ _).2 ⟨h.1, mem_faces_of_subset h.2.2 (by intro; simp; tauto) (by simp)⟩
        | exact (hrel _ _).2 ⟨h.2.1, mem_faces_of_subset h.2.2 (by intro; simp; tauto) (by simp)⟩
        | exact (hrel _ _).2 ⟨h.1.trans h.2.1,
            mem_faces_of_subset h.2.2 (by intro; simp; tauto) (by simp)⟩, by
    convert p.2.2.2 using 1
    ext x
    simp [Fin.exists_fin_succ, eq_comm]⟩
  left_inv f := Subtype.ext (funext fun i => by fin_cases i <;> rfl)
  right_inv p := rfl

/-- The tetrahedra of a manifold ordered by its numbering are the ordered tetrahedra of its
complex. -/
def ordTetrahedronEquiv : T.Simplex 3 ≃ T.preComplex.OrdTetrahedron where
  toFun f := ⟨(f.1 0, f.1 1, f.1 2, f.1 3), ((hrel _ _).1 (f.2.1 0 1 (by decide))).1,
    ((hrel _ _).1 (f.2.1 1 2 (by decide))).1, ((hrel _ _).1 (f.2.1 2 3 (by decide))).1, by
    convert f.2.2 using 1
    ext x
    simp [Fin.exists_fin_succ, eq_comm]⟩
  invFun p := ⟨![p.1.1, p.1.2.1, p.1.2.2.1, p.1.2.2.2], fun i j hij => by
      have h := p.2
      have hm : ∀ {a b}, a ∈ ({p.1.1, p.1.2.1, p.1.2.2.1, p.1.2.2.2} : Finset V) →
          b ∈ ({p.1.1, p.1.2.1, p.1.2.2.1, p.1.2.2.2} : Finset V) → a < b → T.rel a b :=
        fun ha hb hab => (hrel _ _).2 ⟨hab, mem_faces_of_subset h.2.2.2
          (Finset.insert_subset ha (Finset.singleton_subset_iff.2 hb)) (by simp)⟩
      fin_cases i <;> fin_cases j <;>
        first
        | exact absurd hij (by decide)
        | exact hm (by simp) (by simp) h.1
        | exact hm (by simp) (by simp) h.2.1
        | exact hm (by simp) (by simp) h.2.2.1
        | exact hm (by simp) (by simp) (h.1.trans h.2.1)
        | exact hm (by simp) (by simp) (h.2.1.trans h.2.2.1)
        | exact hm (by simp) (by simp) ((h.1.trans h.2.1).trans h.2.2.1), by
    convert p.2.2.2.2 using 1
    ext x
    simp [Fin.exists_fin_succ, eq_comm]⟩
  left_inv f := Subtype.ext (funext fun i => by fin_cases i <;> rfl)
  right_inv p := rfl

/-- The vertices as simplices are the vertices of the complex. -/
theorem card_simplex_zero : Fintype.card (T.Simplex 0) = T.preComplex.vertices.ncard := by
  have hall : T.preComplex.vertices = Set.univ :=
    Set.eq_univ_of_forall fun v => T.singleton_mem v
  rw [hall, Set.ncard_univ, Nat.card_eq_fintype_card]
  refine Fintype.card_congr
    { toFun := fun f => f.1 0
      invFun := fun v => ⟨fun _ => v, fun i j h => absurd h (by omega), by
        simpa using T.singleton_mem v⟩
      left_inv := fun f => Subtype.ext (funext fun i => by rw [Fin.fin_one_eq_zero i])
      right_inv := fun v => rfl }

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Canon.PivotalCategory C] [Preadditive C]
  [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [CategoryTheory.IsAdditiveSpherical k C] [Canon.IsFiniteSemisimpleSpherical k C]
  (hp : ∀ X : C, Canon.PivotalCategory.pivotalIso X = PivotalCategoryB.pivotalIso X)
  {P : Set (Fin 4 → V)} (hsign : ∀ f : T.Simplex 3, f.1 ∈ P ↔ T.sign f = 1)

include hp hsign in
/-- The simplicial invariant of the category model of a labelled oriented singular manifold is
that of the other part of the library. -/
theorem simplicialInvariant_eq_other (hK : T.preComplex.IsSingularManifold)
    (hP : T.preComplex.IsOrientation P)
    (ℓ : T.preComplex.OrdEdge → {X : C // IsSimpleObject k X}) :
    _root_.StateSum.simplicialInvariant (_root_.StateSum.categoryModel k C) T.preComplex P ℓ =
      Canon.StateSum.simplicialInvariant k T (fun e => (ℓ (ordEdgeEquiv T hrel e) : C)) := by
  classical
  have : ∀ X Y : C, Module.Finite k (X ⟶ Y) := CategoryTheory.IsAdditiveSpherical.finite_hom
  rw [_root_.StateSum.simplicialInvariant_eq_ite, if_pos ⟨hK, hP⟩]
  unfold _root_.StateSum.Model.contraction Canon.StateSum.simplicialInvariant pairingContraction
  let _ : Fintype T.preComplex.OrdTriangle := Fintype.ofEquiv _ (ordTriangleEquiv T hrel)
  let _ : Fintype T.preComplex.OrdTetrahedron := Fintype.ofEquiv _ (ordTetrahedronEquiv T hrel)
  rw [finsum_eq_sum_of_fintype]
  have hpair : ∀ X Y : C, Canon.StateSum.homTracePairing k X Y =
      _root_.StateSum.tracePairing (_root_.StateSum.sphericalTrace k) X Y := fun X Y =>
    LinearMap.ext₂ fun f g => _root_.StateSum.endScalar_catTrace_eq_sphericalTrace hp (f ≫ g)
  refine Fintype.sum_bijective (fun s a => s (ordTriangleEquiv T hrel a))
    (Equiv.piCongrLeft (fun x : T.preComplex.OrdTriangle =>
      Fin (Module.finrank k ((_root_.StateSum.categoryModel k C).H
        (ℓ x.edge0) (ℓ x.edge1) (ℓ x.edge2)))) (ordTriangleEquiv T hrel)).symm.bijective
    _ _ fun s => ?_
  rw [finprod_eq_prod_of_fintype]
  refine ((ordTetrahedronEquiv T hrel).prod_comp _).symm.trans (Finset.prod_congr rfl fun τ _ => ?_)
  have hfun : (ordTetrahedronEquiv T hrel τ).toFun = τ.1 :=
    funext fun i => by fin_cases i <;> rfl
  have hkey : ∀ (X Y : C) (hB : Function.Bijective (Canon.StateSum.homTracePairing k X Y).flip)
      (x : X ⟶ Y) (j : Fin (Module.finrank k (X ⟶ Y))),
      _root_.StateSum.tracePairing (_root_.StateSum.sphericalTrace k) X Y x
        (pairingDualBasis (Canon.StateSum.homTracePairing k X Y) hB (Module.finBasis k _) j) =
        (Module.finBasis k (X ⟶ Y)).repr x j := fun X Y hB x j => by
    rw [← hpair]
    exact pairing_dualBasis_eq_repr _ hB _ x j
  have hdual : ∀ (X Y : C) (hB : Function.Bijective (Canon.StateSum.homTracePairing k X Y).flip),
      TensorNetwork.IsDualPair (_root_.StateSum.tracePairing (_root_.StateSum.sphericalTrace k) X Y)
        (Module.finBasis k (X ⟶ Y))
        (pairingDualBasis (Canon.StateSum.homTracePairing k X Y) hB
          (Module.finBasis k _)) := fun X Y hB => by
    rw [← hpair]
    exact isDualPair_pairingDualBasis _ hB _
  have hflip := fun X Y : C => Canon.StateSum.homTracePairing_flip_bijective k X Y
  unfold _root_.StateSum.Model.tetrahedronWeight Canon.StateSum.tetrahedronValue
  by_cases h : τ.1 ∈ P
  · rw [if_pos (hfun.symm ▸ h), if_pos ((hsign τ).1 h)]
    refine ((_root_.StateSum.repr_inverseOrZero_tracePairing₂ _ _ _ _ _
      (hdual _ _ (hflip _ _)) (hdual _ _ (hflip _ _)) (hkey _ _ (hflip _ _))
      (hkey _ _ (hflip _ _)) _ _ _).trans
        (_root_.StateSum.posForm_tmul _ _ _ _ _ _ _ _ _ _ _)).trans ?_
    exact (_root_.StateSum.endScalar_catTrace_eq_sphericalTrace hp _).symm
  · rw [if_neg (hfun.symm ▸ h), if_neg (fun e => h ((hsign τ).2 e))]
    refine ((_root_.StateSum.repr_inverseOrZero_tracePairing₂ _ _ _ _ _
      (hdual _ _ (hflip _ _)) (hdual _ _ (hflip _ _)) (hkey _ _ (hflip _ _))
      (hkey _ _ (hflip _ _)) _ _ _).trans
        (_root_.StateSum.negForm_tmul _ _ _ _ _ _ _ _ _ _ _)).trans ?_
    exact (_root_.StateSum.endScalar_catTrace_eq_sphericalTrace hp _).symm

include hrel hp hsign in
/-- The state sum of this library, computed with any system of simple objects, is that of the
other part of the library, computed with any complete family. -/
theorem invariant_eq_other_stateSum (hC : CategoryTheory.IsFiniteSemisimpleSpherical k C)
    (hdim : IsAdditiveSpherical.categoryDim k C ≠ 0)
    (J : Set {X : C // IsSimpleObject k X})
    (hJ : ∀ X : C, IsSimpleObject k X →
      ∃! a : {X : C // IsSimpleObject k X}, a ∈ J ∧ Nonempty (X ≅ (a : C)))
    (hK : T.preComplex.IsSingularManifold) (hP : T.preComplex.IsOrientation P)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → C}
    (hS : IsCompleteSimpleFamily k S) :
    _root_.StateSum.invariant k J T.preComplex P = Canon.StateSum.stateSum k T S hS := by
  classical
  have hsp : CategoryTheory.IsSplittingFamily k S :=
    CategoryTheory.IsSplittingFamily.of_otherComplete hS
  let φ : ι → {X : C // IsSimpleObject k X} := fun i => ⟨S i, hsp.isSimpleObject i⟩
  have hφ : Function.Injective φ := fun i j h =>
    hsp.2.1 i j ⟨eqToIso (congrArg Subtype.val h)⟩
  have hJ₀ : ∀ X : C, IsSimpleObject k X →
      ∃! a : {X : C // IsSimpleObject k X}, a ∈ Set.range φ ∧ Nonempty (X ≅ (a : C)) := by
    intro X hX
    obtain ⟨i, hi, huniq⟩ := hsp.existsUnique_iso hX
    refine ⟨φ i, ⟨⟨i, rfl⟩, hi⟩, ?_⟩
    rintro a ⟨⟨j, rfl⟩, hj⟩
    rw [huniq j hj]
  rw [(_root_.StateSum.isPLInvariant_invariant_proved hC J (Set.range φ) hJ hJ₀ hdim).2 V
    T.preComplex P hK hP]
  let e : ι ≃ Set.range φ := Equiv.ofInjective φ hφ
  have hq : ∀ X : C, _root_.StateSum.sphericalTrace k X (𝟙 X) = qdim k X := fun X =>
    (_root_.StateSum.qdim_eq_sphericalTrace hp X).symm
  have hdimeq : IsAdditiveSpherical.categoryDim k C =
      Canon.StateSum.categoryDimension k S hS := by
    rw [CategoryTheory.IsAdditiveSpherical.categoryDim_eq_finsum (S := S) hsp.isSimpleObject
      hsp.2.1 (fun X hX => hsp.exists_iso hX), finsum_eq_sum_of_fintype]
    exact Finset.sum_congr rfl fun i _ => by
      rw [← hq, _root_.StateSum.sphericalTrace_id]
  unfold _root_.StateSum.invariant Canon.StateSum.stateSum
  rw [if_pos ⟨hK, hP, hJ₀⟩, T.card_simplex_zero, hdimeq]
  congr 1
  let eℓ : (T.Simplex 1 → ι) ≃ (T.preComplex.OrdEdge → Set.range φ) :=
    (T.ordEdgeEquiv hrel).arrowCongr e
  rw [← finsum_comp_equiv eℓ, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hlab : ∀ f : T.Simplex 1,
      ((eℓ j (T.ordEdgeEquiv hrel f) : {X : C // IsSimpleObject k X}) : C) = S (j f) := fun f => by
    simp [eℓ, e, φ]
  congr 1
  · rw [T.simplicialInvariant_eq_other hrel hp hsign hK hP]
    simp only [hlab]
  · let _ : Fintype T.preComplex.OrdEdge := Fintype.ofEquiv _ (T.ordEdgeEquiv hrel)
    rw [finprod_eq_prod_of_fintype, ← (T.ordEdgeEquiv hrel).prod_comp]
    exact Finset.prod_congr rfl fun f _ => by rw [hq, hlab]

end OrientedSingularManifold

end Canon
