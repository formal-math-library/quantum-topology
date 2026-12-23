import Canon.DerivedGeometry.AlmostFiniteType
import Canon.DerivedGeometry.DG.Coherent
import Canon.Lemmas.DerivedGeometry.AnimatedDG.Conservative
import Canon.Lemmas.DerivedGeometry.EtaleLift.EtaleInvariance
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ToAnimatedFlat
import Canon.Lemmas.DerivedGeometry.IndCoherent.ChartHomology

/-!
# Algebras almost of finite type, on their models

Being almost of finite type is invariant under equivalences of animated algebras, and for the
animated algebra of a semifree dg algebra it says that `H₀` is of finite type and the homology
finitely generated over it.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.2, 1.5.

## Main results

* `DerivedGeometry.animatedAlgebras.isAlmostFiniteType_iff_of_isInvertibleEdge`: invariance.
* `DerivedGeometry.isAlmostFiniteType_toAnimated_iff`: semifree dg algebras.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat CommDGAlgCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

namespace animatedAlgebras

set_option maxHeartbeats 800000 in
/-- Finite generation of a homotopy group passes along isomorphisms of the components and of the
classes of spheres that respect constants and evaluation. -/
theorem finite_homotopyGroup_of_iso (n : ℕ) {m m' : SimplexCategoryᵒᵖ}
    (σ : (animatedAlgebras k).obj m) (τ : (animatedAlgebras k).obj m')
    {i : Fin (m.unop.len + 1)} {j : Fin (m'.unop.len + 1)}
    (a : (piZeroChain σ).obj i ≅ (piZeroChain τ).obj j)
    (b : (sphereClasses n σ).obj i ≅ (sphereClasses n τ).obj j)
    (hc : (sphereConstants n σ).app i ≫ b.hom = a.hom ≫ (sphereConstants n τ).app j)
    (he : (sphereEvaluation n σ).app i ≫ a.hom = b.hom ≫ (sphereEvaluation n τ).app j)
    (h : Module.Finite ((piZeroChain σ).obj i) (homotopyGroup n σ i)) :
    Module.Finite ((piZeroChain τ).obj j) (homotopyGroup n τ j) := by
  classical
  have hmem : ∀ x : homotopyGroup n σ i,
      ((sphereEvaluation n τ).app j).hom (b.hom.hom x.1) = 0 := fun x =>
    (congrArg (fun g => g.hom x.1) he).symm.trans
      ((congrArg a.hom.hom (RingHom.mem_ker.1 x.2)).trans (map_zero _))
  let φ : homotopyGroup n σ i →ₛₗ[a.hom.hom.toRingHom] homotopyGroup n τ j :=
    { toFun := fun x => ⟨b.hom.hom x.1, RingHom.mem_ker.2 (hmem x)⟩
      map_add' := fun x y => Subtype.ext (map_add _ _ _)
      map_smul' := fun r x => Subtype.ext ((map_mul _ _ _).trans
        (congrArg (· * _) (congrArg (fun g => g.hom r) hc))) }
  have hφ : Function.Surjective φ := fun y => by
    have hb : ∀ z, b.hom.hom (b.inv.hom z) = z := fun z =>
      congrArg (fun g => g.hom z) b.inv_hom_id
    have hx : ((sphereEvaluation n σ).app i).hom (b.inv.hom y.1) = 0 := by
      have ha : Function.Injective a.hom.hom := (ConcreteCategory.bijective_of_isIso a.hom).1
      refine ha ((congrArg (fun g => g.hom (b.inv.hom y.1)) he).trans ?_)
      rw [map_zero]
      exact (congrArg ((sphereEvaluation n τ).app j).hom (hb y.1)).trans (RingHom.mem_ker.1 y.2)
    exact ⟨⟨b.inv.hom y.1, RingHom.mem_ker.2 hx⟩, Subtype.ext (hb y.1)⟩
  obtain ⟨t, ht⟩ := h.fg_top
  refine ⟨⟨t.image φ, eq_top_iff.2 fun y hy => ?_⟩⟩
  clear hy
  obtain ⟨x, rfl⟩ := hφ y
  rw [Finset.coe_image]
  induction (ht.ge Submodule.mem_top : x ∈ Submodule.span _ (t : Set _)) using
    Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx => rw [map_smulₛₗ φ]; exact Submodule.smul_mem _ _ hx

/-- Being almost of finite type read at a vertex of a simplex. -/
theorem isAlmostFiniteType_map_iff {m : SimplexCategoryᵒᵖ} (θ : m ⟶ op ⦋0⦌)
    (σ : (animatedAlgebras k).obj m) :
    IsAlmostFiniteType ((animatedAlgebras k).map θ σ) ↔
      Algebra.FiniteType k ((piZeroChain σ).obj (θ.unop.toOrderHom (0 : Fin 1))) ∧
        ∀ n : ℕ, Module.Finite ((piZeroChain σ).obj (θ.unop.toOrderHom (0 : Fin 1)))
          (homotopyGroup n σ (θ.unop.toOrderHom (0 : Fin 1))) := by
  refine and_congr ?_ (forall_congr' fun n => ?_)
  · obtain ⟨a, -, -, -⟩ := exists_iso_map θ σ 0
    exact ⟨fun h => h.equiv (CommAlgCat.algEquivOfIso (a.app (0 : Fin 1))),
      fun h => h.equiv (CommAlgCat.algEquivOfIso (a.app (0 : Fin 1))).symm⟩
  · obtain ⟨a, b, hc, he⟩ := exists_iso_map θ σ n
    have hc' := congrArg (fun t => t.app (0 : Fin 1)) hc
    have he' := congrArg (fun t => t.app (0 : Fin 1)) he
    exact ⟨finite_homotopyGroup_of_iso n _ σ (a.app (0 : Fin 1)) (b.app (0 : Fin 1)) hc' he',
      finite_homotopyGroup_of_iso n σ _ (a.app (0 : Fin 1)).symm (b.app (0 : Fin 1)).symm
        (CommSq.mk hc'.symm).horiz_inv.w.symm (CommSq.mk he'.symm).horiz_inv.w.symm⟩

set_option maxHeartbeats 800000 in
/-- **Being almost of finite type passes along invertible edges.** -/
theorem isAlmostFiniteType_iff_of_isInvertibleEdge
    {v w : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌} (e : SSet.Edge v w)
    (he : InfinityCat.IsInvertibleEdge e) : IsAlmostFiniteType v ↔ IsAlmostFiniteType w := by
  have hv := isAlmostFiniteType_map_iff (SimplexCategory.δ (1 : Fin 2)).op e.edge
  have hw := isAlmostFiniteType_map_iff (SimplexCategory.δ (0 : Fin 2)).op e.edge
  rw [show (animatedAlgebras k).map (SimplexCategory.δ (1 : Fin 2)).op e.edge = v from e.src_eq]
    at hv
  rw [show (animatedAlgebras k).map (SimplexCategory.δ (0 : Fin 2)).op e.edge = w from e.tgt_eq]
    at hw
  refine hv.trans (Iff.trans ?_ hw.symm)
  let h : (0 : Fin 2) ≤ 1 := Fin.zero_le 1
  let σ : (animatedAlgebras k).obj (op ⦋1⦌) := e.edge
  let a : (piZeroChain σ).obj (0 : Fin 2) ≅ (piZeroChain σ).obj (1 : Fin 2) :=
    @asIso _ _ _ _ ((piZeroChain σ).map (homOfLE h))
      (isIso_map'_of_isInvertibleEdge (e.map (piZero k)) (he.map _))
  refine and_congr ⟨fun hf => hf.equiv (CommAlgCat.algEquivOfIso a),
    fun hf => hf.equiv (CommAlgCat.algEquivOfIso a).symm⟩ (forall_congr' fun n => ?_)
  let b : (sphereClasses n σ).obj (0 : Fin 2) ≅ (sphereClasses n σ).obj (1 : Fin 2) :=
    @asIso _ _ _ _ ((sphereClasses n σ).map (homOfLE h))
      (isIso_map'_of_isInvertibleEdge (e.map (invariantAlgebra
        (isProductInvariant_homotopyClassesFunctor (sphere.{u} n)))) (he.map _))
  have hc : (sphereConstants n σ).app (0 : Fin 2) ≫ b.hom =
      a.hom ≫ (sphereConstants n σ).app (1 : Fin 2) :=
    ((sphereConstants n σ).naturality (homOfLE h)).symm
  have hev : (sphereEvaluation n σ).app (0 : Fin 2) ≫ a.hom =
      b.hom ≫ (sphereEvaluation n σ).app (1 : Fin 2) :=
    ((sphereEvaluation n σ).naturality (homOfLE h)).symm
  exact ⟨finite_homotopyGroup_of_iso n σ σ a b hc hev,
    finite_homotopyGroup_of_iso n σ σ a.symm b.symm (CommSq.mk hc.symm).horiz_inv.w.symm
      (CommSq.mk hev.symm).horiz_inv.w.symm⟩

end animatedAlgebras

set_option synthInstance.maxHeartbeats 100000 in
/-- Finite homology of an algebra over itself gives finitely generated homology modules. -/
theorem DGModule.finite_homologyModule_of_hasFiniteHomology {R : CommDGAlgCat.{u} k} {n : ℤ}
    (h : (DGModule.self R.obj).HasFiniteHomology n) :
    Module.Finite R.homologyZero (R.homologyModule n) := by
  classical
  obtain ⟨s, hs, hgen⟩ := h
  let G : {x // x ∈ s} → R.homologyModule n := fun x =>
    toHomologyModule R n ⟨x.1, hs x.2⟩
  let N : Submodule R.homologyZero (R.homologyModule n) :=
    Submodule.span R.homologyZero (Set.range G)
  refine ⟨Submodule.fg_def.2 ⟨Set.range G, Set.finite_range _, eq_top_iff.2 fun y hy => ?_⟩⟩
  clear hy
  obtain ⟨x, rfl⟩ := toHomologyModule_surjective (A := R) n y
  let T : AddSubgroup R.obj.carrier :=
    (N.toAddSubgroup.comap (toHomologyModule R n)).map
      (homogeneousCycles R n).subtype.toAddMonoidHom
  obtain ⟨x', hx', hxx⟩ : x.1 ∈ T := (sup_le ((AddSubgroup.closure_le _).2 (by
      rintro _ ⟨a, ha, hda, z', hz, rfl⟩
      let z : R.obj.carrier := z'
      refine ⟨⟨z * a, mul_zeroCycle_mem_cycles (hs hz) ⟨a, ha, hda⟩⟩, ?_,
        (mul_comm_of_deg_zero ha z).symm⟩
      show toHomologyModule R n _ ∈ N
      rw [toHomologyModule_mul n ⟨z, hs hz⟩ ⟨a, ha, hda⟩]
      exact N.smul_mem _ (Submodule.subset_span ⟨⟨z', hz⟩, rfl⟩))) (by
      rintro _ ⟨c, hc, rfl⟩
      have hd : R.obj.d c ∈ homogeneousBoundaries R n := ⟨c, hc, rfl⟩
      have hz : R.obj.d c ∈ homogeneousCycles R n :=
        (DGModule.self R.obj).boundaries_le_cycles n ⟨c, hc, rfl⟩
      refine ⟨⟨R.obj.d c, hz⟩, ?_, rfl⟩
      show toHomologyModule R n _ ∈ N
      rw [(toHomologyModule_eq_zero_iff _).2 hd]
      exact N.zero_mem)) (hgen x.2)
  obtain rfl : x' = x := Subtype.ext hxx
  exact hx'

variable [Algebra ℚ k]

set_option synthInstance.maxHeartbeats 100000 in
/-- A finitely generated homology module gives a finitely generated homotopy group. -/
theorem finite_homotopyGroup_of_finite_homologyModule (σ : (DGAlgebra k) _⦋0⦌) (N : ℕ)
    (h : Module.Finite (simplexAlgebra σ (0 : Fin 1)).1.homologyZero
      ((simplexAlgebra σ (0 : Fin 1)).1.homologyModule (N : ℤ))) :
    Module.Finite ((animatedAlgebras.piZeroChain ((toAnimated k).app _ σ)).obj (0 : Fin 1))
      (animatedAlgebras.homotopyGroup N ((toAnimated k).app _ σ) (0 : Fin 1)) := by
  classical
  obtain ⟨t, ht⟩ := h.fg_top
  refine ⟨⟨t.image (homotopyGroupEquiv σ (0 : Fin 1) N), eq_top_iff.2 fun c hc => ?_⟩⟩
  clear hc
  obtain ⟨z, rfl⟩ := (homotopyGroupEquiv σ (0 : Fin 1) N).surjective c
  rw [Finset.coe_image]
  induction (ht.ge Submodule.mem_top : z ∈ Submodule.span _ (t : Set _)) using
    Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx => rw [homotopyGroupEquiv_smul]; exact Submodule.smul_mem _ _ hx

set_option maxHeartbeats 1600000 in
/-- **The animated algebra of a semifree dg algebra is almost of finite type** exactly when `H₀`
is of finite type and the homology finitely generated over it. -/
theorem isAlmostFiniteType_toAnimated_iff (σ : (DGAlgebra k) _⦋0⦌) :
    animatedAlgebras.IsAlmostFiniteType ((toAnimated k).app _ σ) ↔
      Algebra.FiniteType k (simplexAlgebra σ (0 : Fin 1)).1.zeroHomology ∧
        ∀ n : ℤ, (DGModule.self (simplexAlgebra σ (0 : Fin 1)).1.obj).HasFiniteHomology n := by
  unfold animatedAlgebras.IsAlmostFiniteType
  refine and_congr ⟨fun h => h.equiv (zeroHomologyEquiv σ (0 : Fin 1)).symm,
    fun h => h.equiv (zeroHomologyEquiv σ (0 : Fin 1))⟩ ⟨fun h n => ?_, fun h N => ?_⟩
  · rcases lt_or_ge n 0 with hn | hn
    · obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree (simplexAlgebra σ (0 : Fin 1)).2
      refine ⟨∅, by simp, fun x hx => ?_⟩
      obtain rfl : x = 0 := G.eq_zero_of_neg hn hx.1
      exact zero_mem _
    · obtain ⟨N, rfl⟩ : ∃ N : ℕ, n = N := ⟨n.toNat, (Int.toNat_of_nonneg hn).symm⟩
      have hN := Prestack.finite_homologyModule_of_finite_homotopyGroup σ N (h N)
      exact DGModule.hasFiniteHomology_self (R := (simplexAlgebra σ (0 : Fin 1)).1) hN
  · have hN := DGModule.finite_homologyModule_of_hasFiniteHomology
      (R := (simplexAlgebra σ (0 : Fin 1)).1) (h N)
    exact finite_homotopyGroup_of_finite_homologyModule σ N hN

end DerivedGeometry

end
