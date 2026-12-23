import Canon.Lemmas.DerivedGeometry.AnimatedDG.MapsToPointsEquivalence
import Canon.Lemmas.DerivedGeometry.Cells.PolynomialExtension
import Canon.Lemmas.DerivedGeometry.DGHom.DerivationCycle
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Fibre.QuasiSmooth
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Tangent.Trivial
import Canon.Lemmas.DerivedGeometry.SingularSupport.DerivationExtension
import Canon.Lemmas.DerivedGeometry.SupportConditions.ExteriorKernel

/-!
# Koszul charts

Let `U` be a semifree algebra without higher homology with `H₀(U)` smooth, and kill cycles
`t₁, …, tₙ` of degree zero by cells of degree one.  The result `R` maps to the exterior algebra on
`n` generators of degree one over `B = H₀(R)`, the odd derivations dual to the cells lie over the
contractions by the coordinates, and their classes span the classes of degree two of `R`.

* `DerivedGeometry.SupportConditions.chartCells t`: the cells;
* `DerivedGeometry.SupportConditions.exists_koszulChart`: the chart;
* `DerivedGeometry.SupportConditions.exists_smoothModel`: models of smooth algebras.
-/

universe u

open CategoryTheory DirectSum CommDGAlgCat

namespace DerivedGeometry

open DGModule DG FreeGenerators

attribute [local instance] CellExtension.order FreeGenerators.order

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- Classes of degree two span as soon as the functional of every cycle is, on the generators of
degree one, a combination of theirs modulo the linear differential. -/
theorem span_range_eq_top_of_classValue {R : CommDGAlgCat.{u} k} [Fact (IsSemifree R)]
    (G : FreeGenerators R) (hexact : Amplitude.IsExactAfterTensor G)
    (hcontract : ∀ d, ∃ h : G.linearPiece (d + 1) →ₗ[R.zeroHomology] G.linearPiece (d + 2),
      ∀ z, G.linearDiff (d + 1) (h (G.linearDiff (d + 1) z)) = G.linearDiff (d + 1) z)
    {ι : Type*} [Fintype ι]
    (ξ : ι → homCycles (differentials R) (DGModule.self R.obj) (-1))
    (h : ∀ g : homCycles (differentials R) (DGModule.self R.obj) (-1),
      ∃ (c : ι → R.zeroHomology) (Ψ : G.Index → R.zeroHomology), ∀ o, G.degree o = 1 →
        classValue G G g.1 o - ∑ j, c j * classValue G G (ξ j).1 o =
          Finsupp.linearCombination R.zeroHomology Ψ (G.linearPart (R.obj.d (G.gen o)))) :
    Submodule.span R.zeroHomology (Set.range fun j => homClass (ξ j)) = ⊤ := by
  refine eq_top_iff.2 fun y _ => ?_
  obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨c, Ψ, hc⟩ := h g
  suffices e : (homClass g : DegreeTwoClass R) = ∑ j, c j • homClass (ξ j) from
    (congrArg (· ∈ Submodule.span R.zeroHomology (Set.range fun j => homClass (ξ j))) e).mpr
      (sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
  refine (degreeTwoClassHom_bijective G hexact hcontract).1 ?_
  rw [map_sum, degreeTwoClassHom_homClass]
  simp only [map_smul, degreeTwoClassHom_homClass]
  let q := ((degreeOneCoboundaries G).submoduleOf (degreeOneCocycles G)).mkQ
  change q (classFunctional G g) = ∑ j, c j • q (classFunctional G (ξ j))
  simp only [← map_smul, ← map_sum]
  let L := Finsupp.linearCombination R.zeroHomology Ψ
  refine (Submodule.Quotient.eq _).2 ⟨L.comp (G.linearPiece 0).subtype, LinearMap.ext fun z => ?_⟩
  let T : G.LinearModule →ₗ[R.zeroHomology] R.zeroHomology :=
    Finsupp.linearCombination R.zeroHomology (classValue G G g.1) -
      (∑ j, c j • Finsupp.linearCombination R.zeroHomology (classValue G G (ξ j).1)) -
      L.comp G.linearD
  have hTz : T z.1 = 0 := by
    rw [← z.1.sum_single, map_finsuppSum]
    refine Finset.sum_eq_zero fun o ho => ?_
    show T (Finsupp.single o (z.1 o)) = 0
    rw [← Finsupp.smul_single_one, map_smul]
    refine smul_eq_zero_of_right _ ?_
    simp only [T, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul, G.linearD_single,
      smul_eq_mul, one_mul]
    exact sub_eq_zero.2 (hc o (by_contra fun hne =>
      Finsupp.mem_support_iff.1 ho (G.mem_linearPiece.1 z.2 o hne)))
  simp only [T, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply] at hTz
  simp only [Submodule.subtype_apply, Submodule.coe_sub, Submodule.coe_sum, LinearMap.sub_apply,
    LinearMap.sum_apply, Submodule.coe_smul, LinearMap.smul_apply, classFunctional_apply]
  exact (sub_eq_zero.1 hTz).symm

variable [IsNoetherianRing k] {U : CommDGAlgCat.{u} k} (GU : FreeGenerators U)
  [Algebra.Smooth k U.zeroHomology]

/-- Over a smooth algebra without higher homology, a semilinear functional on the generators of
degree one that kills boundaries comes from degree zero. -/
theorem exists_evalValues_eq_of_smooth
    (hU : ∀ m : ℤ, m ≠ 0 → (DGModule.self U.obj).HomologyVanishes m)
    {A : CommDGAlgCat.{u} k} (f : U ⟶ A) (φ : GU.Index → A.zeroHomology)
    (hφ : ∀ i, GU.degree i = 2 → evalValues GU f φ (GU.linearPart (U.obj.d (GU.gen i))) = 0) :
    ∃ ψ : GU.Index → A.zeroHomology, ∀ i, GU.degree i = 1 →
      φ i = evalValues GU f ψ (GU.linearPart (U.obj.d (GU.gen i))) := by
  let _ : Module U.zeroHomology A.zeroHomology := Module.compHom _ (mapZeroHomology f).toRingHom
  have he : ∀ (v : GU.Index → A.zeroHomology) (w : GU.LinearModule),
      Finsupp.linearCombination U.zeroHomology v w = evalValues GU f v w := fun v w => by
    induction w using Finsupp.induction_linear with
    | zero => rw [map_zero, LinearMap.map_zero]
    | add a b ha hb => rw [map_add, LinearMap.map_add, ha, hb]
    | single i c => rw [Finsupp.linearCombination_single, evalValues_single]; rfl
  simp only [← he] at hφ ⊢
  refine exists_extension_of_projective GU (fun z hz hzd => ?_) φ hφ
  obtain ⟨w, hw, hwz⟩ := Koszul.exists_linearDWith_eq_of_smooth GU
    (fun q hq b hb hdb => hU q (by omega) ⟨hb, hdb⟩) U.zeroHomology le_rfl z hz
    (by rw [GU.linearDWith_self]; exact hzd)
  exact ⟨w, hw, by rw [← GU.linearDWith_self]; exact hwz⟩

namespace CellExtension

variable (E : CellExtension U) (hone : ∀ l, E.degree l = 1)

omit [IsNoetherianRing k] [Algebra.Smooth k U.zeroHomology] in
/-- A functional read on the image of the linear complex of the base. -/
theorem linearCombination_linearComplexMap_incl
    (v : (E.generators GU).Index → E.total.zeroHomology) (w : GU.LinearModule) :
    Finsupp.linearCombination E.total.zeroHomology v
        (linearComplexMap (E.generators GU) GU E.incl w) =
      evalValues GU E.incl (fun i => v (E.baseIndex GU i)) w := by
  induction w using Finsupp.induction_linear with
  | zero => rw [LinearMap.map_zero, map_zero, LinearMap.map_zero]
  | add a b ha hb => rw [LinearMap.map_add, map_add, LinearMap.map_add, ha, hb]
  | single i c =>
    rw [linearComplexMap_single, map_smul, ← E.gen_baseIndex GU, FreeGenerators.linearPart_gen,
      Finsupp.linearCombination_single, evalValues_single, one_smul, smul_eq_mul]

include hone in
/-- Over a smooth algebra without higher homology, classes dual to cells of degree one along
cycles span. -/
theorem span_classes_eq_top [Fintype E.Index] [DecidableEq E.Index]
    (hU : ∀ m : ℤ, m ≠ 0 → (DGModule.self U.obj).HomologyVanishes m)
    (ξ : E.Index → homCycles (differentials E.total) (DGModule.self E.total.obj) (-1))
    (hbase : ∀ j i, classValue (E.generators GU) (E.generators GU) (ξ j).1
      (E.baseIndex GU i) = 0)
    (hcell : ∀ j l, classValue (E.generators GU) (E.generators GU) (ξ j).1
      (E.cellIndex GU l) = if l = j then 1 else 0) :
    Submodule.span E.total.zeroHomology (Set.range fun j => homClass (ξ j)) = ⊤ := by
  let G := E.generators GU
  obtain ⟨hexact, hfin⟩ := E.isExactAfterTensor_and_isFiniteDegreeOne GU hone (h := 𝟙 _)
    G (fun m b _ _ a ha hba => ⟨a, ha, hba.symm⟩)
    (fun m a ha hda => ⟨a, ha, hda, 0, zero_mem _, by rw [map_zero, add_zero]; rfl⟩) hU
  have hsurj := E.surjective_mapZeroHomology_incl (fun _ hm _ ha => GU.eq_zero_of_neg hm ha)
    fun l => (hone l).ge
  have : IsNoetherianRing U.zeroHomology := Algebra.FiniteType.isNoetherianRing k _
  have : Algebra.FiniteType k E.total.zeroHomology := Algebra.FiniteType.of_surjective _ hsurj
  have : IsNoetherianRing E.total.zeroHomology := Algebra.FiniteType.isNoetherianRing k _
  obtain ⟨N, π, hπ⟩ :=
    Algebra.FiniteType.iff_quotient_mvPolynomial''.1 ‹Algebra.FiniteType k E.total.zeroHomology›
  choose x hx using fun l => toZeroHomology_surjective (R := E.total) (π (MvPolynomial.X l))
  have hx' : Function.Surjective (Presentation.classMap x) := by
    rw [show Presentation.classMap x = π from MvPolynomial.algHom_ext fun l => by
      show E.total.toZeroHomology (MvPolynomial.aeval x (MvPolynomial.X l)) = _
      rw [MvPolynomial.aeval_X]
      exact hx l]
    exact hπ
  have : Fact (IsSemifree E.total) := ⟨G.isSemifree⟩
  refine span_range_eq_top_of_classValue G hexact
    (Amplitude.exists_contraction G x hx' hexact hfin) ξ fun g => ?_
  let cv := classValue G G g.1
  obtain ⟨ψ, hψ⟩ := exists_evalValues_eq_of_smooth GU hU E.incl (fun i => cv (E.baseIndex GU i))
    fun i _ => by
      rw [← E.linearCombination_linearComplexMap_incl GU, ← linearPart_map G GU,
        E.incl.hom.map_d, ← evalValues_id]
      exact evalValues_classValue_linearPart_d G G (𝟙 _) (toValueModule g) _
  let Ψ : G.Index → E.total.zeroHomology :=
    fun o => (Sum.elim ψ (fun _ => 0) : GU.Index ⊕ E.Index → _) (ofLex o)
  let L := Finsupp.linearCombination E.total.zeroHomology Ψ
  let c : E.Index → E.total.zeroHomology := fun j =>
    cv (E.cellIndex GU j) - L (G.linearPart (E.total.obj.d (G.gen (E.cellIndex GU j))))
  refine ⟨c, Ψ, fun o ho => ?_⟩
  rcases E.generators_cases GU o with ⟨i, rfl⟩ | ⟨l, rfl⟩
  · have h0 : ∑ j, c j * classValue G G (ξ j).1 (E.baseIndex GU i) = 0 :=
      Finset.sum_eq_zero fun j _ => mul_eq_zero_of_right _ (hbase j i)
    rw [h0, sub_zero, E.gen_baseIndex GU, ← E.incl.hom.map_d, linearPart_map G GU,
      E.linearCombination_linearComplexMap_incl GU]
    exact hψ i ho
  · have hl : ∑ j, c j * classValue G G (ξ j).1 (E.cellIndex GU l) = c l := by
      rw [Finset.sum_eq_single l
        (fun j _ hj => mul_eq_zero_of_right _ ((hcell j l).trans (if_neg hj.symm))) (by simp)]
      exact (congrArg (c l * ·) ((hcell l l).trans (if_pos rfl))).trans (mul_one _)
    rw [hl]
    exact sub_sub_cancel _ _

include GU hone in
/-- The chart of an extension by cells of degree one along cycles of degree zero. -/
theorem exists_chart (hU : ∀ m : ℤ, m ≠ 0 → (DGModule.self U.obj).HomologyVanishes m)
    (t : E.Index → U.zeroCycles)
    (hval : ∀ l, E.val l = FreeExtension.monomial U E.degree 0 (t l).1)
    {n : ℕ} (p : E.Index ≃ Fin n) {B : Type u} [CommRing B] [Algebra k B]
    (π : U.zeroHomology →ₐ[k] B) (hπ : Function.Surjective π)
    (hker : RingHom.ker π = Ideal.span (Set.range fun l => U.toZeroHomology (t l))) :
    ∃ (ρ : E.total ⟶ SupportConditions.exteriorDG k B (Fin n → B))
      (e : E.total.zeroHomology ≃ₐ[k] B)
      (ξ : Fin n → homCycles (differentials E.total) (DGModule.self E.total.obj) (-1)),
      (∀ u, ρ.hom.toAlgHom (E.incl.hom.toAlgHom u) =
        algebraMap B (ExteriorAlgebra B (Fin n → B)) (π (GU.classZero u))) ∧
      (∀ j, ρ.hom.toAlgHom (E.gen (p.symm j)) = ExteriorAlgebra.ι B (Pi.single j (1 : B))) ∧
      (∀ a : E.total.zeroCycles, ρ.hom.toAlgHom a.1 =
        algebraMap B (ExteriorAlgebra B (Fin n → B)) (e (toZeroHomology _ a))) ∧
      (∀ j a, ρ.hom.toAlgHom ((derivationOfCycle (ξ j)).1 a) =
        (SupportConditions.contractionDerivation k (LinearMap.proj j : (Fin n → B) →ₗ[B] B)).1
          (ρ.hom.toAlgHom a)) ∧
      Submodule.span E.total.zeroHomology (Set.range fun j => homClass (ξ j)) = ⊤ := by
  classical
  let _ : Fintype E.Index := Fintype.ofEquiv _ p.symm
  let G := E.generators GU
  let Λ := SupportConditions.exteriorDG k B (Fin n → B)
  have hUneg : ∀ m : ℤ, m < 0 → ∀ a ∈ U.obj.deg m, a = 0 :=
    fun _ hm _ ha => GU.eq_zero_of_neg hm ha
  let deg₀ : B →ₐ[k] Λ.zeroCycles :=
    (IsScalarTower.toAlgHom k B (ExteriorAlgebra B (Fin n → B))).codRestrict _ fun b =>
      ⟨show algebraMap B (ExteriorAlgebra B (Fin n → B)) b ∈
          SupportConditions.exteriorDeg k B (Fin n → B) ((0 : ℕ) : ℤ) from
        SupportConditions.mem_exteriorDeg.2 (SetLike.algebraMap_mem_graded _ b), rfl⟩
  let g : U ⟶ Λ := GU.pointHom π ≫ ofZeroCyclesHom deg₀
  have hg : ∀ u, g.hom.toAlgHom u =
      algebraMap B (ExteriorAlgebra B (Fin n → B)) (π (GU.classZero u)) := fun _ => rfl
  have hcoe : ∀ c : U.zeroCycles, GU.classZero c.1 = U.toZeroHomology c := fun c =>
    congrArg U.toZeroHomology (Subtype.ext (decompose_of_mem_same _ c.2.1))
  have hy : ∀ l, (ExteriorAlgebra.ι B (Pi.single (p l) 1 : Fin n → B) : Λ.obj.carrier) ∈
      Λ.obj.deg (E.degree l : ℤ) := fun l => by
    rw [hone l]
    exact SupportConditions.ι_mem_exteriorDG _
  let ρ : E.total ⟶ Λ := lift g hy fun l => by
    rw [hval, extend_coeff, hg, hcoe, RingHom.mem_ker.1 (hker ▸ Ideal.subset_span ⟨l, rfl⟩ :
      U.toZeroHomology (t l) ∈ RingHom.ker π), map_zero]
    rfl
  have hρi : ∀ u, ρ.hom.toAlgHom (E.incl.hom.toAlgHom u) = g.hom.toAlgHom u := fun u =>
    congrArg (fun F : U ⟶ Λ => F.hom.toAlgHom u) (show E.incl ≫ ρ = g from incl_lift _ _ _)
  have hρg : ∀ l, ρ.hom.toAlgHom (E.gen l) =
      ExteriorAlgebra.ι B (Pi.single (p l) 1 : Fin n → B) := fun l => lift_gen _ _ _ l
  obtain ⟨q, hq⟩ := E.exists_residueQuotientEquiv
    (m := Ideal.span (Set.range fun l => U.toZeroHomology (t l))) hUneg (fun l => (hone l).ge) t
    hval (fun l => Ideal.subset_span ⟨l, rfl⟩) hone le_rfl
  let e : E.total.zeroHomology ≃ₐ[k] B := q.symm.trans
    ((Ideal.quotientEquivAlgOfEq k hker.symm).trans
      (Ideal.quotientKerAlgEquivOfSurjective hπ))
  have he : ∀ c, e (mapZeroHomology E.incl c) = π c := fun c => by
    rw [← hq]
    simp only [e, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]
    rfl
  choose δ hδi hδg using fun j : E.Index => E.exists_oddDerivation_extension hUneg hone
    (fun l => (t l).1) (fun l => (t l).2.1) hval 0
    (fun l => if l = j then 1 else 0) fun l => by
      split_ifs
      exacts [SetLike.one_mem_graded _, zero_mem _]
  choose ξ hξ using fun j => exists_derivationOfCycle_eq G (δ j)
  have hδi' : ∀ j a, (δ j).1 (E.incl.hom.toAlgHom a) = 0 := fun j a =>
    (hδi j a).trans (map_zero E.incl.hom.toAlgHom)
  refine ⟨ρ, e, fun j => ξ (p.symm j), fun c => by rw [hρi, hg],
    fun j => by rw [hρg, Equiv.apply_symm_apply], fun a => ?_, fun j a => ?_, ?_⟩
  · obtain ⟨b, hb, hba⟩ := E.exists_incl_eq hUneg (fun l => (hone l).ge) a.2.1
    let c : U.zeroCycles := ⟨b, hb, hUneg (0 - 1) (by norm_num) _ (U.obj.d_mem hb)⟩
    rw [show a = zeroCyclesMap E.incl c from Subtype.ext hba.symm]
    change ρ.hom.toAlgHom (E.incl.hom.toAlgHom c.1) =
      algebraMap B _ (e (mapZeroHomology E.incl (U.toZeroHomology c)))
    rw [he, hρi, hg, hcoe]
  · rw [hξ]
    refine G.map_oddDerivation_eq ρ _ _ (fun o => ?_) a
    change _ = CliffordAlgebra.contractLeft (LinearMap.proj j : (Fin n → B) →ₗ[B] B) _
    rcases E.generators_cases GU o with ⟨i, rfl⟩ | ⟨l, rfl⟩
    · rw [E.gen_baseIndex GU, hδi', map_zero, hρi, hg, CliffordAlgebra.contractLeft_algebraMap]
    · rw [E.gen_cellIndex GU, hδg, hρi, hg, hρg, CliffordAlgebra.contractLeft_ι,
        LinearMap.proj_apply, Pi.single_apply, apply_ite GU.classZero, apply_ite π]
      simp only [map_one, map_zero, p.eq_symm_apply, eq_comm]
  · rw [show (Set.range fun j => homClass (ξ (p.symm j))) = Set.range fun l => homClass (ξ l) from
      p.symm.surjective.range_comp fun l => homClass (ξ l)]
    refine E.span_classes_eq_top GU hone hU ξ (fun l i => ?_) fun l l' => ?_
    · show G.classZero ((derivationOfCycle (ξ l)).1 (G.gen (E.baseIndex GU i))) = 0
      rw [hξ, E.gen_baseIndex GU, hδi', map_zero]
    · show G.classZero ((derivationOfCycle (ξ l)).1 (G.gen (E.cellIndex GU l'))) = _
      rw [hξ, E.gen_cellIndex GU, hδg]
      split_ifs <;> simp

end CellExtension

namespace SupportConditions

/-- Cells of degree one that kill given cycles of degree zero. -/
noncomputable abbrev chartCells {U : CommDGAlgCat.{u} k} {n : ℕ} (t : Fin n → U.zeroCycles) :
    CellExtension U :=
  CellExtension.ofCycles U (ι := ULift.{u} (Fin n)) (fun _ => 1) (fun j => (t j.down).1)
    (fun j => by simpa using (t j.down).2.1) fun j => (t j.down).2.2

include GU in
/-- **Koszul charts.** The extension of a smooth algebra without higher homology by cells killing
cycles maps to the exterior algebra, and classes over the coordinate contractions span the classes
of degree two. -/
theorem exists_koszulChart (hU : ∀ m : ℤ, m ≠ 0 → (DGModule.self U.obj).HomologyVanishes m)
    {n : ℕ} (t : Fin n → U.zeroCycles) {B : Type u} [CommRing B] [Algebra k B]
    (π : U.zeroHomology →ₐ[k] B) (hπ : Function.Surjective π)
    (hker : RingHom.ker π = Ideal.span (Set.range fun j => U.toZeroHomology (t j))) :
    ∃ (ρ : (chartCells t).total ⟶ exteriorDG k B (Fin n → B))
      (e : (chartCells t).total.zeroHomology ≃ₐ[k] B)
      (ξ : Fin n → homCycles (differentials (chartCells t).total)
        (DGModule.self (chartCells t).total.obj) (-1)),
      (∀ u, ρ.hom.toAlgHom ((chartCells t).incl.hom.toAlgHom u) =
        algebraMap B (ExteriorAlgebra B (Fin n → B)) (π (GU.classZero u))) ∧
      (∀ j, ρ.hom.toAlgHom ((chartCells t).gen (ULift.up j)) =
        ExteriorAlgebra.ι B (Pi.single j (1 : B))) ∧
      (∀ a : (chartCells t).total.zeroCycles, ρ.hom.toAlgHom a.1 =
        algebraMap B (ExteriorAlgebra B (Fin n → B)) (e (toZeroHomology _ a))) ∧
      (∀ j a, ρ.hom.toAlgHom ((derivationOfCycle (ξ j)).1 a) =
        (contractionDerivation k (LinearMap.proj j : (Fin n → B) →ₗ[B] B)).1
          (ρ.hom.toAlgHom a)) ∧
      Submodule.span (chartCells t).total.zeroHomology
        (Set.range fun j => homClass (ξ j)) = ⊤ :=
  (chartCells t).exists_chart GU (fun _ => rfl) hU (fun l => t l.down) (fun _ => rfl)
    Equiv.ulift π hπ (hker.trans (congrArg Ideal.span (ULift.down_surjective.range_comp _).symm))

omit [IsNoetherianRing k] in
/-- Every algebra has a semifree model without higher homology. -/
theorem exists_smoothModel (C : Type u) [CommRing C] [Algebra k C] :
    ∃ (U : CommDGAlgCat.{u} k) (_ : FreeGenerators U) (_ : U.zeroHomology ≃ₐ[k] C),
      ∀ m : ℤ, m ≠ 0 → (DGModule.self U.obj).HomologyVanishes m := by
  let f : groundAlgebra k ⟶ ofAlgebra k C := fromGround _
  have hC : ∀ m : ℤ, m < 0 → ∀ c ∈ (ofAlgebra k C).obj.deg m, c = 0 := fun m hm c hc =>
    eq_zero_of_mem_degreeZeroDeg hm.ne hc
  obtain ⟨E, p, -, hp, hpk⟩ := CellExtension.exists_factorization f
    (fun _ hm _ ha => (groundGenerators k).eq_zero_of_neg hm ha) hC
  let G := E.generators (groundGenerators k)
  let χ : E.total.zeroHomology →ₐ[k] C :=
    Ideal.Quotient.liftₐ E.total.zeroBoundaries (p.hom.toAlgHom.comp E.total.zeroCycles.val)
      fun z hz => by
        obtain ⟨w, -, hw⟩ := hz
        change p.hom.toAlgHom z.1 = 0
        rw [← hw, p.hom.map_d]
        rfl
  have hχ : ∀ z, χ (toZeroHomology E.total z) = p.hom.toAlgHom z.1 := fun _ => rfl
  refine ⟨E.total, G, AlgEquiv.ofBijective χ ⟨?_, fun c => ?_⟩, fun m hm z hz => ?_⟩
  · refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
    obtain ⟨z, rfl⟩ := toZeroHomology_surjective a
    obtain ⟨w, hw, -, hdw⟩ := hpk 0 z.1 z.2.1 ((hχ z).symm.trans ha) z.2.2
    exact Ideal.Quotient.eq_zero_iff_mem.2 ⟨w, by simpa using hw, hdw⟩
  · obtain ⟨a, ha, hac⟩ := hp 0 c (mem_degreeZeroDeg_zero c)
    exact ⟨toZeroHomology E.total ⟨a, ha, G.eq_zero_of_neg (by norm_num : (0 : ℤ) - 1 < 0)
      (E.total.obj.d_mem ha)⟩, (hχ _).trans hac⟩
  · obtain ⟨w, hw, -, hdw⟩ := hpk m z hz.1
      (eq_zero_of_mem_degreeZeroDeg hm (p.hom.map_mem hz.1)) hz.2
    exact ⟨w, hw, hdw⟩

end SupportConditions

end DerivedGeometry
