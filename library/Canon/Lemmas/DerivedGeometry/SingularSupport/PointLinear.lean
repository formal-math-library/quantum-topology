import Canon.Lemmas.DerivedGeometry.SingularSupport.CellLinear
import Canon.Lemmas.DerivedGeometry.SingularSupport.FieldCycles

/-!
# Killing the first homology of the linear complex at a closed point

Let the `H₀` of `B` be a finite field extension of the ground field, let the linear complex be
exact above degree one, and attach cells of degree two along cycles whose linear parts are a basis
of its first homology, with dual functionals given.  The linear complex of the extension is
acyclic.

* `DerivedGeometry.linearD_linearComplexMap`: maps of linear complexes commute with `d`;
* `DerivedGeometry.CellExtension.exists_linearD_eq_of_dual`: acyclicity.
-/

universe u

open CategoryTheory CommDGAlgCat

namespace DerivedGeometry

attribute [local instance] CellExtension.order FreeGenerators.order

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- The map of linear complexes commutes with the differentials. -/
theorem linearD_linearComplexMap {A B : CommDGAlgCat.{u} k} (GA : FreeGenerators A)
    (GB : FreeGenerators B) (φ : B ⟶ A) (z : GB.LinearModule) :
    GA.linearD (linearComplexMap GA GB φ z) = linearComplexMap GA GB φ (GB.linearD z) := by
  induction z using Finsupp.induction_linear with
  | zero => rw [LinearMap.map_zero, map_zero, map_zero, LinearMap.map_zero]
  | add x y hx hy => rw [LinearMap.map_add, map_add, map_add, LinearMap.map_add, hx, hy]
  | single i h =>
    rw [linearComplexMap_single, map_smul, GB.linearD_single, LinearMap.map_smulₛₗ,
      ← linearPart_map GA GB, φ.hom.map_d, GA.linearPart_d]
    rfl

namespace CellExtension

variable {B : CommDGAlgCat.{u} k} (E : CellExtension B) (G : FreeGenerators B)

theorem linearComplexMap_baseIndex (z : G.LinearModule) (j : G.Index) :
    linearComplexMap (E.generators G) G E.incl z (E.baseIndex G j) =
      mapZeroHomology E.incl (z j) := by
  induction z using Finsupp.induction_linear with
  | zero => rw [LinearMap.map_zero]; simp
  | add x y hx hy =>
    rw [LinearMap.map_add, Finsupp.add_apply, Finsupp.add_apply, map_add]
    exact congrArg₂ (· + ·) hx hy
  | single i h =>
    rw [linearComplexMap_single, ← E.gen_baseIndex G, FreeGenerators.linearPart_gen,
      Finsupp.smul_apply, smul_eq_mul]
    by_cases e : i = j
    · simp [e]
    · rw [Finsupp.single_eq_of_ne (fun q => e ((E.baseIndex_inj G).1 q).symm),
        Finsupp.single_eq_of_ne (Ne.symm e), map_zero, mul_zero]

theorem linearComplexMap_cellIndex (z : G.LinearModule) (l : E.Index) :
    linearComplexMap (E.generators G) G E.incl z (E.cellIndex G l) = 0 := by
  induction z using Finsupp.induction_linear with
  | zero => rw [LinearMap.map_zero]; simp
  | add x y hx hy =>
    rw [LinearMap.map_add, Finsupp.add_apply]
    exact (congrArg₂ (· + ·) hx hy).trans (add_zero 0)
  | single i h =>
    rw [linearComplexMap_single, ← E.gen_baseIndex G, FreeGenerators.linearPart_gen,
      Finsupp.smul_apply, Finsupp.single_eq_of_ne fun q => E.baseIndex_ne_cellIndex G i l q.symm,
      smul_zero]

theorem linearComplexMap_injective (hf : Function.Injective (mapZeroHomology E.incl)) :
    Function.Injective (linearComplexMap (E.generators G) G E.incl) := fun z z' h =>
  Finsupp.ext fun j => hf (by
    rw [← linearComplexMap_baseIndex, ← linearComplexMap_baseIndex, h])

/-- A combination vanishing on the cells comes from the base. -/
theorem exists_linearComplexMap_eq (hf : Function.Surjective (mapZeroHomology E.incl))
    {x : (E.generators G).LinearModule} (hx : ∀ l, x (E.cellIndex G l) = 0) :
    ∃ z : G.LinearModule, linearComplexMap (E.generators G) G E.incl z = x ∧
      ∀ j, x (E.baseIndex G j) = 0 → z j = 0 := by
  classical
  choose s hs using hf
  refine ⟨(x.comapDomain _ (baseIndex_injective E G).injOn).mapRange
      (fun h => if h = 0 then 0 else s h) (if_pos rfl), Finsupp.ext fun i => ?_, fun j hj => ?_⟩
  · rcases E.generators_cases G i with ⟨j, rfl⟩ | ⟨l, rfl⟩
    · rw [linearComplexMap_baseIndex, Finsupp.mapRange_apply, Finsupp.comapDomain_apply]
      split_ifs with h
      · rw [map_zero, h]
      · exact hs _
    · rw [linearComplexMap_cellIndex, hx]
  · rw [Finsupp.mapRange_apply, Finsupp.comapDomain_apply, if_pos hj]

/-- **Killing `H₁` of the linear complex.** -/
theorem exists_linearD_eq_of_dual [Fintype E.Index] [DecidableEq E.Index]
    (hbij : Function.Bijective (mapZeroHomology E.incl))
    (hF : ∀ x : (E.generators G).LinearModule,
      (∀ i, (E.generators G).degree i ≠ 0 → x i = 0) →
        ∃ y : (E.generators G).LinearModule,
          (∀ i, (E.generators G).degree i ≠ 1 → y i = 0) ∧ (E.generators G).linearD y = x)
    (hex : ∀ (d : ℕ), 2 ≤ d → ∀ (N : Type u) [AddCommGroup N] [Module B.zeroHomology N]
      (z : G.Index →₀ N), (∀ i, G.degree i ≠ d → z i = 0) → G.linearDWith N z = 0 →
        ∃ w : G.Index →₀ N, (∀ i, G.degree i ≠ d + 1 → w i = 0) ∧ G.linearDWith N w = z)
    (hn : ∀ l, E.degree l = 2) (e : E.Index → B.obj.carrier)
    (hval : ∀ l, E.val l = FreeExtension.monomial B E.degree 0 (e l))
    (φ : E.Index → (G.LinearModule →ₗ[B.zeroHomology] B.zeroHomology))
    (hφ : ∀ j w, (∀ i, G.degree i ≠ 2 → w i = 0) → φ j (G.linearD w) = 0)
    (hdual : ∀ j l, φ j (G.linearPart (e l)) = if j = l then 1 else 0)
    (hspan : ∀ z : G.LinearModule, (∀ i, G.degree i ≠ 1 → z i = 0) → G.linearD z = 0 →
      ∃ w : G.LinearModule, (∀ i, G.degree i ≠ 2 → w i = 0) ∧
        z = (∑ l, φ l z • G.linearPart (e l)) + G.linearD w)
    (n : ℕ) (x : (E.generators G).LinearModule)
    (hx : ∀ i, (E.generators G).degree i ≠ n → x i = 0) (hxd : (E.generators G).linearD x = 0) :
    ∃ y : (E.generators G).LinearModule, (∀ i, (E.generators G).degree i ≠ n + 1 → y i = 0) ∧
      (E.generators G).linearD y = x := by
  classical
  let L := linearComplexMap (E.generators G) G E.incl
  let f := mapZeroHomology E.incl
  have hLd : ∀ z, (E.generators G).linearD (L z) = L (G.linearD z) :=
    linearD_linearComplexMap _ G E.incl
  have hcell : ∀ l, (E.generators G).linearD (Finsupp.single (E.cellIndex G l) 1) =
      L (G.linearPart (e l)) := fun l => by
    rw [FreeGenerators.linearD_single, one_smul, gen_cellIndex, E.d_gen, hval]
    exact linearPart_map (E.generators G) G E.incl (e l)
  have hsupp : ∀ {d : ℕ} (w : G.LinearModule), (∀ i, G.degree i ≠ d → w i = 0) →
      ∀ i, (E.generators G).degree i ≠ d → L w i = 0 := fun w hw i hi => by
    rcases E.generators_cases G i with ⟨j, rfl⟩ | ⟨l, rfl⟩
    · rw [linearComplexMap_baseIndex, hw j hi, map_zero]
    · exact linearComplexMap_cellIndex E G w l
  rcases Nat.lt_or_ge n 3 with hlt | hge
  swap
  · refine (E.exists_linearDWith_eq_of_lt G _ (d := n) (fun l => by rw [hn l]; omega)
      (fun N => hex n (by omega) N) x hx (by rw [FreeGenerators.linearDWith_self]; exact hxd)).imp
      fun w hw => ?_
    rwa [FreeGenerators.linearDWith_self] at hw
  interval_cases n
  · exact hF x hx
  · obtain ⟨z, rfl, hz⟩ := E.exists_linearComplexMap_eq G hbij.2 fun l =>
      hx _ (by rw [degree_cellIndex, hn l]; decide)
    have hz1 : ∀ i, G.degree i ≠ 1 → z i = 0 := fun i hi => hz i (hx _ hi)
    have hzd : G.linearD z = 0 := linearComplexMap_injective E G hbij.1
      ((hLd z).symm.trans (hxd.trans (LinearMap.map_zero L).symm))
    obtain ⟨w, hw, hzw⟩ := hspan z hz1 hzd
    refine ⟨(∑ l, f (φ l z) • Finsupp.single (E.cellIndex G l) 1) + L w, fun i hi => ?_, ?_⟩
    · rw [Finsupp.add_apply, hsupp w hw i hi, add_zero, Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne, smul_zero]
      rintro rfl
      exact hi (by rw [degree_cellIndex, hn l])
    · rw [map_add, map_sum, hLd]
      simp only [map_smul, hcell]
      conv_rhs => rw [hzw, LinearMap.map_add, map_sum]
      simp only [LinearMap.map_smulₛₗ]
      rfl
  · choose c hc using fun l => hbij.2 (x (E.cellIndex G l))
    let y : (E.generators G).LinearModule :=
      x - ∑ l, f (c l) • Finsupp.single (E.cellIndex G l) 1
    obtain ⟨z, hzy, hz⟩ := E.exists_linearComplexMap_eq G hbij.2 (x := y) fun l => by
      rw [Finsupp.sub_apply, Finsupp.finsetSum_apply, Finset.sum_eq_single l]
      · rw [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one, hc, sub_self]
      · intro o _ ho
        rw [Finsupp.smul_apply,
          Finsupp.single_eq_of_ne fun q => ho ((E.cellIndex_inj G).1 q).symm, smul_zero]
      · exact fun h => absurd (Finset.mem_univ l) h
    have hz2 : ∀ i, G.degree i ≠ 2 → z i = 0 := fun i hi => hz i (by
      rw [Finsupp.sub_apply, Finsupp.finsetSum_apply, hx (E.baseIndex G i) hi, zero_sub, neg_eq_zero]
      exact Finset.sum_eq_zero fun l _ => by
        rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne (E.baseIndex_ne_cellIndex G i l),
          smul_zero])
    have hxy : x = L z + ∑ l, f (c l) • Finsupp.single (E.cellIndex G l) 1 := by
      rw [show L z = y from hzy, sub_add_cancel]
    have hrel : G.linearD z + ∑ l, c l • G.linearPart (e l) = 0 :=
      linearComplexMap_injective E G hbij.1 (by
        rw [LinearMap.map_add, map_sum, LinearMap.map_zero, ← hxd, hxy, map_add, map_sum, hLd]
        simp only [map_smul, hcell, LinearMap.map_smulₛₗ]
        rfl)
    have hc0 : ∀ j, c j = 0 := fun j => by
      have := congrArg (φ j) hrel
      rw [map_add, hφ j z hz2, zero_add, map_sum, map_zero] at this
      simpa [hdual, Finset.sum_ite_eq] using this
    simp only [hc0, map_zero, zero_smul, Finset.sum_const_zero, add_zero] at hxy hrel
    obtain ⟨w, hw, hwz⟩ := hex 2 le_rfl B.zeroHomology z hz2
      (by rw [FreeGenerators.linearDWith_self]; exact hrel)
    rw [FreeGenerators.linearDWith_self] at hwz
    exact ⟨L w, hsupp w hw, by rw [hLd, hwz, hxy]⟩

end CellExtension

end DerivedGeometry
