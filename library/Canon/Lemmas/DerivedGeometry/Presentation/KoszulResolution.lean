import Canon.DerivedGeometry.DG.DegreeZeroAlgebra
import Canon.Lemmas.DerivedGeometry.AnimatedDG.SemifreeHom
import Canon.Lemmas.DerivedGeometry.Cells.Semifree
import Canon.Lemmas.DerivedGeometry.EtaleLift.AdjoinUniversal
import Canon.Lemmas.DerivedGeometry.Presentation.SmoothPresentation

/-!
# Koszul resolutions of complete intersections

The Koszul algebra of a list of polynomials is semifree on the variables in degree zero and one
generator of degree one for each polynomial. When the list is weakly regular it resolves the
quotient. So a smooth algebra with free differentials over a field of characteristic zero, such
as the functions on an affine algebraic group, has a semifree resolution on generators of degree
at most one.

## Main definitions

* `DerivedGeometry.koszulCells`, `DerivedGeometry.koszul`: the Koszul algebra of a list.

## Main results

* `DerivedGeometry.exists_koszul_primitive`: it resolves the quotient by a regular list.
* `DerivedGeometry.exists_resolution_degree_le_one`: resolutions of smooth algebras with free
  differentials.
-/

universe u

open CategoryTheory MvPolynomial RingTheory DirectSum CommDGAlgCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- An algebra, as the cycles of degree zero of itself in degree zero. -/
noncomputable def toOfAlgebraCycles (A : Type u) [CommRing A] [Algebra k A] :
    A →ₐ[k] zeroCycles (ofAlgebra k A) :=
  (AlgHom.id k A).codRestrict (zeroCycles (ofAlgebra k A))
    fun x => ⟨mem_degreeZeroDeg_zero x, rfl⟩

/-- A map out of an algebra in degree zero given by cycles of degree zero. -/
noncomputable def descOfAlgebra {A : Type u} [CommRing A] [Algebra k A] {T : CommDGAlgCat.{u} k}
    (a : A →ₐ[k] zeroCycles T) : ofAlgebra k A ⟶ T :=
  ObjectProperty.homMk
    { toAlgHom := (zeroCycles T).val.comp a
      map_mem := fun {i x} hx => by
        rcases eq_or_ne i 0 with rfl | h
        · exact (a x).2.1
        · rw [show x = 0 from eq_zero_of_mem_degreeZeroDeg h hx]
          exact (map_zero ((zeroCycles T).val.comp a)).symm ▸ zero_mem _
      map_d := fun x => ((congrArg ((zeroCycles T).val.comp a) (rfl : (0 : A) = 0)).trans
        (map_zero _)).trans (a x).2.2.symm }

variable [Algebra ℚ k] {ι : Type} (l : List (MvPolynomial ι k))

/-- The degrees of the generators of a Koszul algebra. -/
def koszulDegree (i : ULift.{u} (ι ⊕ Fin l.length)) : ℕ :=
  Sum.elim (fun _ => 0) (fun _ => 1) i.down

/-- An order on the generators of a Koszul algebra. -/
@[reducible] noncomputable def koszulOrder : LinearOrder (ULift.{u} (ι ⊕ Fin l.length)) :=
  @linearOrderOfSTO _ WellOrderingRel _ (Classical.decRel _)

attribute [local instance] koszulOrder

/-- A variable of degree zero is a cycle of the free extension. -/
noncomputable def freeVariable (i : ι) :
    zeroCycles (freeExtension (groundAlgebra k) (koszulDegree l)) :=
  ⟨FreeExtension.gen (groundAlgebra k) (koszulDegree l) ⟨Sum.inl i⟩,
    FreeExtension.gen_mem (B := groundAlgebra k) (n := koszulDegree l) ⟨Sum.inl i⟩,
    (FreeExtension.coeffD_monomial (B := groundAlgebra k) (n := koszulDegree l) _ _).trans
      ((congrArg _ (DGAlgCat.d_unit (groundAlgebra k).obj)).trans (map_zero _))⟩

omit [Algebra ℚ k] in
/-- An element of negative degree of a free extension of the ground ring is zero. -/
theorem freeExtension_ground_eq_zero {N : ℤ} (hN : N < 0)
    {p : FreeExtension (groundAlgebra k) (koszulDegree l)}
    (hp : p ∈ FreeExtension.deg (groundAlgebra k) (koszulDegree l) N) : p = 0 :=
  FreeExtension.deg_induction (C := fun p => p = 0) hp rfl
    (fun p q hp hq => by rw [hp, hq, add_zero]) fun e a ha => by
    rw [groundAlgebra_deg_eq_zero (k := k) (N - FreeExtension.weight (koszulDegree l) e)
      (by omega) a ha, map_zero]

/-- The cells of the Koszul algebra: the variables, and a generator bounding each polynomial. -/
@[reducible] noncomputable def koszulCells : CellExtension (groundAlgebra k) where
  Index := ULift.{u} (ι ⊕ Fin l.length)
  order := koszulOrder l
  degree := koszulDegree l
  val i := Sum.elim (fun _ => 0) (fun j => (aeval (freeVariable l) (l.get j)).1) i.down
  val_mem i := by
    obtain ⟨i | j⟩ := i
    · exact zero_mem _
    · exact (aeval (freeVariable l) (l.get j)).2.1
  d_val i := by
    obtain ⟨i | j⟩ := i
    · exact map_zero _
    · refine freeExtension_ground_eq_zero l (N := 0 - 1) (by omega) ?_
      exact FreeExtension.deriv_mem _ (aeval (freeVariable l) (l.get j)).2.1

/-- The Koszul algebra of a list of polynomials. -/
noncomputable def koszul : CommDGAlgCat.{u} k :=
  (koszulCells l).total

/-- The Koszul algebra is semifree on the variables and the generators of degree one. -/
noncomputable def koszulGenerators : FreeGenerators (koszul l) where
  Index := ULift.{u} (ι ⊕ Fin l.length)
  order := koszulOrder l
  gen := (koszulCells l).gen
  degree := koszulDegree l
  gen_mem := (koszulCells l).gen_mem
  basis := Finsupp.basisSingleOne (R := k)
    (ι := FreeExtension.Exponent (koszulDegree l))
  basis_eq e := by
    refine (congrFun Finsupp.coe_basisSingleOne e).trans ?_
    exact ((FreeExtension.orderedMonomial_gen (B := groundAlgebra k) (n := koszulDegree l) e.1).trans
      (FreeExtension.monomial_coe e 1)).symm

/-- The generators have degree at most one. -/
theorem koszulGenerators_degree_le (i : (koszulGenerators l).Index) :
    (koszulGenerators l).degree i ≤ 1 := by
  obtain ⟨i | j⟩ := i
  · exact zero_le_one
  · exact le_rfl

/-- The Koszul algebra is semifree. -/
theorem isSemifree_koszul : IsSemifree (koszul l) :=
  ⟨_, (koszulGenerators l).order, (koszulGenerators l).gen, (koszulGenerators l).degree,
    (koszulGenerators l).gen_mem,
    fun i hi => mul_self_eq_zero_of_odd hi ((koszulGenerators l).gen_mem i),
    (koszulGenerators l).basis, (koszulGenerators l).basis_eq⟩

/-- The polynomials as cycles of degree zero of the Koszul algebra. -/
noncomputable def koszulPoint : MvPolynomial ι k →ₐ[k] zeroCycles (koszul l) :=
  aeval fun i => ⟨(koszulCells l).gen ⟨Sum.inl i⟩, (koszulCells l).gen_mem ⟨Sum.inl i⟩,
    ((koszulCells l).d_gen ⟨Sum.inl i⟩).trans rfl⟩

/-- A variable as a cycle of degree zero is the generator. -/
theorem koszulPoint_X (i : ι) :
    (koszulPoint l (X i)).1 = (koszulCells l).gen ⟨Sum.inl i⟩ :=
  congrArg Subtype.val (aeval_X _ i)

/-- The generators of degree one bound the polynomials. -/
theorem d_koszulGen (j : Fin l.length) :
    (koszul l).obj.d ((koszulCells l).gen ⟨Sum.inr j⟩) = (koszulPoint l (l.get j)).1 := by
  refine ((koszulCells l).d_gen ⟨Sum.inr j⟩).trans ?_
  have e : ((zeroCycles (freeExtension (groundAlgebra k) (koszulDegree l))).val.comp
      (aeval (freeVariable l)) :
        MvPolynomial ι k →ₐ[k] FreeExtension (groundAlgebra k) (koszulDegree l)) =
      ((zeroCycles (koszul l)).val.comp (koszulPoint l) :
        MvPolynomial ι k →ₐ[k] FreeExtension (groundAlgebra k) (koszulDegree l)) :=
    MvPolynomial.algHom_ext fun i => by
      show (aeval (freeVariable l) (X i)).1 = (koszulPoint l (X i)).1
      rw [aeval_X, koszulPoint_X]
      rfl
  exact AlgHom.congr_fun e (l.get j)

variable {T : CommDGAlgCat.{u} k}

/-- The values of a map out of the Koszul algebra on its generators. -/
noncomputable def koszulValue (a : MvPolynomial ι k →ₐ[k] zeroCycles T)
    (b : Fin l.length → T.obj.deg 1) (i : ULift.{u} (ι ⊕ Fin l.length)) : T.obj.carrier :=
  Sum.elim (fun i => (a (X i)).1) (fun j => (b j).1) i.down

/-- The values have the degrees of the generators. -/
theorem koszulValue_mem (a : MvPolynomial ι k →ₐ[k] zeroCycles T)
    (b : Fin l.length → T.obj.deg 1) (i : (koszulCells l).Index) :
    koszulValue l a b i ∈ T.obj.deg ((koszulCells l).degree i : ℤ) := by
  obtain ⟨i | j⟩ := i
  · exact (a (X i)).2.1
  · exact (b j).2

/-- Values on the variables and bounding elements for the polynomials give a map out of the
Koszul algebra. -/
theorem exists_koszul_hom (a : MvPolynomial ι k →ₐ[k] zeroCycles T)
    (b : Fin l.length → T.obj.deg 1) (hb : ∀ j, T.obj.d (b j).1 = (a (l.get j)).1) :
    ∃ h : koszul l ⟶ T, ∀ i, h.hom.toAlgHom ((koszulCells l).gen i) = koszulValue l a b i := by
  have key : ∀ q, CellExtension.extend (E := koszulCells l) (fromGround T)
      (koszulValue_mem l a b) (aeval (freeVariable l) q).1 = (a q).1 := fun q => by
    have e : (CellExtension.extend (E := koszulCells l) (fromGround T)
        (koszulValue_mem l a b)).comp
          ((zeroCycles (freeExtension (groundAlgebra k) (koszulDegree l))).val.comp
            (aeval (freeVariable l))) = (zeroCycles T).val.comp a :=
      MvPolynomial.algHom_ext fun i => by
        show CellExtension.extend (E := koszulCells l) (fromGround T) (koszulValue_mem l a b)
          (aeval (freeVariable l) (X i)).1 = (a (X i)).1
        rw [aeval_X]
        exact CellExtension.extend_gen (E := koszulCells l) (fromGround T)
          (koszulValue_mem l a b) ⟨Sum.inl i⟩
    exact AlgHom.congr_fun e q
  refine ⟨CellExtension.lift (E := koszulCells l) (fromGround T) (koszulValue_mem l a b)
    fun i => ?_, fun i => CellExtension.lift_gen _ _ _ i⟩
  obtain ⟨i | j⟩ := i
  · exact (a (X i)).2.2.trans (map_zero _).symm
  · exact (hb j).trans (key (l.get j)).symm

/-- Maps out of the Koszul algebra agree when they agree on its generators. -/
theorem koszul_hom_ext {h h' : koszul l ⟶ T}
    (e : ∀ i, h.hom.toAlgHom ((koszulCells l).gen i) =
      h'.hom.toAlgHom ((koszulCells l).gen i)) : h = h' :=
  (koszulGenerators l).hom_ext e

omit [Algebra ℚ k] in
/-- The relations of a regular list are regular on the cycles of the polynomial algebra. -/
theorem mem_relationCycles_of_mul (hl : Sequence.IsWeaklyRegular (MvPolynomial ι k) l) (i : ℕ)
    (hi : i < l.length) (q : ℤ) {z : MvPolynomial ι k}
    (hz : z ∈ homogeneousCycles (ofAlgebra k (MvPolynomial ι k)) q)
    (hzF : z * l[i] ∈ relationCycles (ofAlgebra k (MvPolynomial ι k))
      (⊥ ⊔ Ideal.ofList ((l.take i).map (toOfAlgebraCycles (k := k) (MvPolynomial ι k)))) q) :
    z ∈ relationCycles (ofAlgebra k (MvPolynomial ι k))
      (⊥ ⊔ Ideal.ofList ((l.take i).map (toOfAlgebraCycles (k := k) (MvPolynomial ι k)))) q := by
  rcases eq_or_ne q 0 with rfl | hq
  · let J : Ideal (MvPolynomial ι k) := Ideal.ofList (l.take i)
    have hle : relationCycles (ofAlgebra k (MvPolynomial ι k))
        (⊥ ⊔ Ideal.ofList ((l.take i).map (toOfAlgebraCycles (k := k) (MvPolynomial ι k)))) 0 ≤ J.restrictScalars k := by
      refine relationCycles_le ?_ fun w _ c hc => ?_
      · rintro _ ⟨w, -, rfl⟩
        exact zero_mem _
      · rw [bot_sup_eq] at hc
        have hle' : Ideal.ofList ((l.take i).map (toOfAlgebraCycles (k := k) (MvPolynomial ι k))) ≤
            J.comap (zeroCycles (ofAlgebra k (MvPolynomial ι k))).val := by
          refine Ideal.span_le.2 fun p hp => ?_
          obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
          exact Ideal.subset_span hr
        exact J.mul_mem_left w (hle' hc)
    have h₁ : z * l[i] ∈ J := hle hzF
    have h₂ : z ∈ J := by
      have hreg := hl.regular_mod_prev i hi
      have hI : (J • ⊤ : Submodule _ (MvPolynomial ι k)) = J := Ideal.mul_top _
      rw [(Submodule.quotEquivOfEq _ _ hI).isSMulRegular_congr _,
        isSMulRegular_iff_right_eq_zero_of_smul] at hreg
      have := hreg (Ideal.Quotient.mk _ z) (by
        show Ideal.Quotient.mk _ (l[i] * z) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, mul_comm]
        exact h₁)
      exact Ideal.Quotient.eq_zero_iff_mem.1 this
    refine Submodule.mem_sup_right ?_
    rw [← one_mul z]
    refine Submodule.mul_mem_mul (R := k) (A := (ofAlgebra k (MvPolynomial ι k)).obj.carrier)
      ⟨mem_degreeZeroDeg_zero 1, rfl⟩ ⟨toOfAlgebraCycles (k := k) (MvPolynomial ι k) z, Submodule.mem_sup_right ?_, rfl⟩
    have := Ideal.mem_map_of_mem (toOfAlgebraCycles (k := k) (MvPolynomial ι k)).toRingHom h₂
    rw [show J = Ideal.ofList (l.take i) from rfl, Ideal.map_ofList] at this; exact this
  · rw [show z = 0 from eq_zero_of_mem_degreeZeroDeg hq hz.1]
    exact zero_mem _

variable {B : Type u} [CommRing B] [Algebra k B]

/-- The Koszul algebra of a regular list maps onto the quotient with acyclic kernel. -/
theorem exists_koszul_primitive (hl : Sequence.IsWeaklyRegular (MvPolynomial ι k) l)
    {φ : MvPolynomial ι k →ₐ[k] B} (hφ : Function.Surjective φ)
    (hker : RingHom.ker φ = Ideal.ofList l) :
    ∃ π : koszul l ⟶ ofAlgebra k B, Function.Surjective π.hom.toAlgHom ∧
      ∀ a, π.hom.toAlgHom a = 0 → (koszul l).obj.d a = 0 →
        ∃ c, π.hom.toAlgHom c = 0 ∧ (koszul l).obj.d c = a := by
  have hzero : ∀ {m : ℤ}, m ≠ 0 → ∀ x : (ofAlgebra k B).obj.carrier,
      x ∈ (ofAlgebra k B).obj.deg m → x = 0 := fun hm _ hx => eq_zero_of_mem_degreeZeroDeg hm hx
  have hf : ∀ p ∈ l, φ p = 0 := fun p hp =>
    RingHom.mem_ker.1 (hker ▸ Ideal.subset_span hp)
  obtain ⟨π, hπ⟩ := exists_koszul_hom l ((toOfAlgebraCycles B).comp φ) (fun _ => 0) fun j =>
    (map_zero _).trans (hf _ (l.get_mem j)).symm
  have hπsurj : Function.Surjective π.hom.toAlgHom := fun y => by
    obtain ⟨p, rfl⟩ := hφ y
    have e : (π.hom.toAlgHom.comp ((zeroCycles (koszul l)).val.comp (koszulPoint l)) :
        MvPolynomial ι k →ₐ[k] B) = φ :=
      MvPolynomial.algHom_ext fun i =>
        (congrArg π.hom.toAlgHom (koszulPoint_X l i)).trans (hπ ⟨Sum.inl i⟩)
    exact ⟨_, AlgHom.congr_fun e p⟩
  -- the iterated Koszul algebra of the list
  let P := MvPolynomial ι k
  let lz : List (zeroCycles (ofAlgebra k P)) := l.map (toOfAlgebraCycles P)
  have hlen : lz.length = l.length := List.length_map _
  have hquot := isHomologyQuotient_adjoinAlong lz (isHomologyQuotient_id (A := ofAlgebra k P))
    fun i hi q z hz hzF => by
      have hi' : i < l.length := hlen ▸ hi
      simp only [lz, List.getElem_map, ← List.map_take] at hzF ⊢
      exact mem_relationCycles_of_mul l hl i hi' q hz hzF
  obtain ⟨ι', Y, hι, hY, hdesc, hext⟩ := exists_oddCells lz (𝟙 (ofAlgebra k P))
  rw [Category.id_comp] at hι
  let C := (adjoinAlong lz (𝟙 (ofAlgebra k P))).1
  -- maps between the two algebras over the quotient
  obtain ⟨u, hu⟩ := exists_koszul_hom l
    ((zeroCyclesMap ι').comp (toOfAlgebraCycles P))
    (fun j => Y (j.cast hlen.symm)) fun j => by
      refine (hY _).trans ?_
      rw [hι]
      simp [lz]
      rfl
  obtain ⟨v, hv, hvY⟩ := hdesc (descOfAlgebra (koszulPoint l))
    (fun j => ⟨(koszulCells l).gen ⟨Sum.inr (j.cast hlen)⟩,
      (koszulCells l).gen_mem ⟨Sum.inr (j.cast hlen)⟩⟩) fun j => by
      refine (d_koszulGen l (j.cast hlen)).trans ?_
      show (koszulPoint l (l.get (j.cast hlen))).1 = (koszulPoint l (lz.get j).1).1
      rw [show (lz.get j).1 = l.get (j.cast hlen) by simp only [lz, List.get_eq_getElem, List.getElem_map, Fin.val_cast]; rfl]
  obtain ⟨π', hπ', hπ'Y⟩ := hdesc (descOfAlgebra
    ((toOfAlgebraCycles B).comp φ)) (fun _ => 0) fun j => by
      refine (map_zero _).trans (Eq.symm ?_)
      show φ (lz.get j).1 = 0
      rw [show (lz.get j).1 = l.get (j.cast hlen) by simp only [lz, List.get_eq_getElem, List.getElem_map, Fin.val_cast]; rfl]
      exact hf _ (l.get_mem _)
  have huv : u ≫ v = 𝟙 _ := koszul_hom_ext l fun i => by
    show v.hom.toAlgHom (u.hom.toAlgHom _) = _
    rw [hu]
    obtain ⟨i | j⟩ := i
    · show v.hom.toAlgHom (ι'.hom.toAlgHom (X i)) = _
      refine (congrArg (fun t : ofAlgebra k P ⟶ _ => t.hom.toAlgHom (X i)) hv).trans ?_
      show (koszulPoint l (X i)).1 = _
      rw [koszulPoint_X]
      rfl
    · show v.hom.toAlgHom (Y (j.cast hlen.symm)).1 = _
      rw [hvY]
      rfl
  have huπ : u ≫ π' = π := koszul_hom_ext l fun i => by
    show π'.hom.toAlgHom (u.hom.toAlgHom _) = _
    rw [hu, hπ]
    obtain ⟨i | j⟩ := i
    · show π'.hom.toAlgHom (ι'.hom.toAlgHom (X i)) = _
      refine (congrArg (fun t : ofAlgebra k P ⟶ _ => t.hom.toAlgHom (X i)) hπ').trans ?_
      rfl
    · show π'.hom.toAlgHom (Y (j.cast hlen.symm)).1 = _
      rw [hπ'Y]
      rfl
  refine ⟨π, hπsurj, CommDGAlgCat.exists_kernel_primitive π fun m a ha hπa hda => ?_⟩
  rcases lt_or_ge m 0 with hm₀ | hm₀
  · exact ⟨0, zero_mem _, map_zero _,
      (map_zero _).trans (freeExtension_ground_eq_zero l hm₀ ha).symm⟩
  have hua : u.hom.toAlgHom a ∈ homogeneousCycles C m :=
    ⟨u.hom.map_mem ha, by
      show C.obj.d _ = 0
      rw [← u.hom.map_d, hda, map_zero]⟩
  obtain ⟨z, hz, hzb⟩ := hquot.surjective m _ hua
  have hbd : u.hom.toAlgHom a ∈ homogeneousBoundaries C m := by
    rw [← sub_add_cancel (u.hom.toAlgHom a) ((adjoinAlong lz (𝟙 _)).2.hom.toAlgHom z)]
    refine add_mem hzb ?_
    rcases eq_or_ne m 0 with rfl | hm
    · refine (hquot.mem_boundaries_iff 0 z hz).2 (Submodule.mem_sup_right ?_)
      rw [← one_mul z]
      refine Submodule.mul_mem_mul (R := k) (A := (ofAlgebra k P).obj.carrier)
        ⟨mem_degreeZeroDeg_zero 1, rfl⟩ ⟨⟨z, hz⟩, Submodule.mem_sup_right ?_, rfl⟩
      have hφz : φ z = 0 := by
        have h₁ : π'.hom.toAlgHom (u.hom.toAlgHom a) = 0 :=
          (congrArg (fun t : koszul l ⟶ _ => t.hom.toAlgHom a) huπ).trans hπa
        obtain ⟨w, hw, hw'⟩ := hzb
        have h₂ : π'.hom.toAlgHom (u.hom.toAlgHom a) =
            π'.hom.toAlgHom ((adjoinAlong lz (𝟙 _)).2.hom.toAlgHom z) := by
          rw [← sub_eq_zero, ← map_sub, ← hw']
          exact (π'.hom.map_d w).trans rfl
        rw [h₁, ← hι] at h₂
        exact (congrArg (fun t : ofAlgebra k P ⟶ _ => t.hom.toAlgHom z) hπ').symm.trans h₂.symm
      have := Ideal.mem_map_of_mem (toOfAlgebraCycles (k := k) P).toRingHom
        (show z ∈ Ideal.ofList l from hker ▸ RingHom.mem_ker.2 hφz)
      rw [Ideal.map_ofList] at this
      exact this
    · rw [show z = 0 from eq_zero_of_mem_degreeZeroDeg hm hz.1, map_zero]
      exact zero_mem _
  obtain ⟨c, hc, hdc⟩ := hbd
  refine ⟨v.hom.toAlgHom c, v.hom.map_mem hc, ?_, ?_⟩
  · exact hzero (by omega) _ (π.hom.map_mem (v.hom.map_mem hc))
  · rw [← v.hom.map_d, hdc]
    exact congrArg (fun t : koszul l ⟶ koszul l => t.hom.toAlgHom a) huv

/-- A smooth algebra with free differentials over a field of characteristic zero has a semifree
resolution on generators of degree at most one. -/
theorem exists_resolution_degree_le_one [IsDomain k] [IsNoetherianRing k] [Algebra.Smooth k B]
    [Module.Free B (KaehlerDifferential k B)] :
    ∃ (R : CommDGAlgCat.{u} k) (G : FreeGenerators R) (π : R ⟶ ofAlgebra k B),
      IsSemifree R ∧ (∀ i, G.degree i ≤ 1) ∧ Function.Surjective π.hom.toAlgHom ∧
        ∀ a, π.hom.toAlgHom a = 0 → R.obj.d a = 0 →
          ∃ c, π.hom.toAlgHom c = 0 ∧ R.obj.d c = a := by
  obtain ⟨ι, -, φ, l, hφ, hker, hl⟩ := exists_regular_presentation (k := k) (B := B)
  obtain ⟨π, hπ, hπ'⟩ := exists_koszul_primitive l hl hφ hker
  exact ⟨koszul l, koszulGenerators l, π, isSemifree_koszul l, koszulGenerators_degree_le l,
    hπ, hπ'⟩

end DerivedGeometry
