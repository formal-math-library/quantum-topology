import Canon.Lemmas.DerivedGeometry.AnimatedDG.HomotopyLifting
import Canon.Lemmas.DerivedGeometry.ClosedSupport.CellBaseChange
import Canon.Lemmas.DerivedGeometry.EtaleLift.AdjoinUniversal
import Canon.Lemmas.DerivedGeometry.EtaleLift.CellHomology
import Canon.Lemmas.DerivedGeometry.SupportConditions.KoszulChart

/-!
# Cells killing a regular sequence of an algebra

Let `U` be a connective dg algebra with homology the algebra `B` in degree zero, and let the
values in `B` of cycles `t₁, …, tₙ` form a weakly regular sequence generating the kernel of a
surjection `B → A`.  Then the cells killing the cycles give a model of `A`.

* `DerivedGeometry.SupportConditions.isHomologyBijective_chartCells`: the model.
-/

universe u

open CategoryTheory DirectSum CommDGAlgCat RingTheory

namespace DerivedGeometry.SupportConditions

variable {k : Type u} [CommRing k] {U : CommDGAlgCat.{u} k} {B : Type u} [CommRing B] [Algebra k B]

/-- A homogeneous cycle with value zero in a quasi-isomorphism to an algebra bounds. -/
theorem mem_homogeneousBoundaries_of_map_eq_zero {q : U ⟶ ofAlgebra k B}
    (hq : IsHomologyBijective q) {m : ℤ} {z : U.obj.carrier}
    (hz : z ∈ homogeneousCycles U m) (h : q.hom.toAlgHom z = 0) :
    z ∈ homogeneousBoundaries U m := by
  obtain ⟨c, hc⟩ := hq.2 z hz.2 ⟨0, (map_zero _).trans h.symm⟩
  refine ⟨decompose U.obj.deg c (m + 1), SetLike.coe_mem _, ?_⟩
  rw [d_decompose, hc, add_sub_cancel_right, decompose_of_mem_same _ hz.1]

/-- The values of the cycles of degree zero. -/
noncomputable def cycleValue (q : U ⟶ ofAlgebra k B) : U.zeroCycles →ₐ[k] B :=
  q.hom.toAlgHom.comp U.zeroCycles.val

/-- Every element is the value of a cycle of degree zero. -/
theorem surjective_cycleValue {q : U ⟶ ofAlgebra k B} (hq : IsHomologyBijective q) :
    Function.Surjective (cycleValue q) := fun y => by
  obtain ⟨a, b, ha, hb⟩ := hq.1 y rfl
  refine ⟨⟨decompose U.obj.deg a 0, SetLike.coe_mem _, ?_⟩, ?_⟩
  · rw [d_decompose, ha, decompose_zero]
    rfl
  · show q.hom.toAlgHom (decompose U.obj.deg a 0 : U.obj.carrier) = y
    rw [map_decompose]
    have hy : q.hom.toAlgHom a = y := by
      rw [← hb]
      exact (add_zero _).symm
    rw [hy]
    exact decompose_of_mem_same _ (mem_degreeZeroDeg_zero y)

/-- A cycle of degree zero vanishes in homology modulo an ideal when its value lies in the image
of the ideal. -/
theorem mem_relationCycles_of_cycleValue_mem {q : U ⟶ ofAlgebra k B}
    (hq : IsHomologyBijective q) {I : Ideal U.zeroCycles} (z : U.zeroCycles)
    (h : cycleValue q z ∈ I.map (cycleValue q)) :
    z.1 ∈ relationCycles U I 0 := by
  obtain ⟨c, hc, hcz⟩ :=
    (Ideal.mem_map_iff_of_surjective _ (surjective_cycleValue hq)).1 h
  have hb : z.1 - c.1 ∈ homogeneousBoundaries U 0 :=
    mem_homogeneousBoundaries_of_map_eq_zero hq
      ⟨sub_mem z.2.1 c.2.1, by
        show U.obj.d (z.1 - c.1) = 0
        rw [map_sub, z.2.2, c.2.2, sub_zero]⟩
      (by rw [map_sub]; exact sub_eq_zero.2 hcz.symm)
  rw [← sub_add_cancel z.1 c.1]
  refine add_mem (boundaries_le_relationCycles _ _ hb) ?_
  rw [← one_mul c.1]
  exact mul_mem_relationCycles ⟨SetLike.one_mem_graded _, DGAlgCat.d_unit _⟩ hc

/-- Values of cycles vanishing in homology modulo an ideal lie in its image. -/
theorem map_mem_of_mem_relationCycles (q : U ⟶ ofAlgebra k B) {I : Ideal U.zeroCycles} {m : ℤ}
    {z : U.obj.carrier} (h : z ∈ relationCycles U I m) :
    q.hom.toAlgHom z ∈ I.map (cycleValue q) := by
  refine relationCycles_le
    (M := ((I.map (cycleValue q)).restrictScalars k).comap q.hom.toAlgHom.toLinearMap)
    ?_ (fun w _ c hc => ?_) h
  · rintro _ ⟨w, -, rfl⟩
    show q.hom.toAlgHom (U.obj.d w) ∈ I.map (cycleValue q)
    rw [show q.hom.toAlgHom (U.obj.d w) = (0 : B) from q.hom.map_d w]
    exact zero_mem (I.map (cycleValue q))
  · show q.hom.toAlgHom (w * c.1) ∈ I.map (cycleValue q)
    rw [map_mul]
    exact Ideal.mul_mem_left (I.map (cycleValue q)) _ (Ideal.mem_map_of_mem _ hc)

/-- The values identify `H₀` with the algebra. -/
noncomputable def zeroHomologyValueEquiv {q : U ⟶ ofAlgebra k B} (hq : IsHomologyBijective q) :
    U.zeroHomology ≃ₐ[k] B :=
  AlgEquiv.ofBijective
    (Ideal.Quotient.liftₐ U.zeroBoundaries (cycleValue q) fun z ⟨w, _, hw⟩ => by
      show q.hom.toAlgHom z.1 = (0 : B)
      rw [← hw]
      exact q.hom.map_d w)
    ⟨(injective_iff_map_eq_zero _).2 fun a ha => by
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨w, hw, hdw⟩ := mem_homogeneousBoundaries_of_map_eq_zero hq ⟨z.2.1, z.2.2⟩
        (show q.hom.toAlgHom z.1 = (0 : B) from ha)
      exact Ideal.Quotient.eq_zero_iff_mem.2 ⟨w, by simpa using hw, hdw⟩,
    fun y => by
      obtain ⟨z, hz⟩ := surjective_cycleValue hq y
      exact ⟨toZeroHomology U z, hz⟩⟩

/-- A map to an algebra is the class in degree zero followed by the values. -/
theorem zeroHomologyValueEquiv_classZero (G : FreeGenerators U) {q : U ⟶ ofAlgebra k B}
    (hq : IsHomologyBijective q) (x : U.obj.carrier) :
    zeroHomologyValueEquiv hq (G.classZero x) = q.hom.toAlgHom x := by
  induction x using DirectSum.Decomposition.inductionOn U.obj.deg with
  | zero => rw [map_zero, map_zero, map_zero]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | @homogeneous m a =>
    obtain ⟨a, ha⟩ := a
    rcases eq_or_ne m 0 with rfl | hm
    · show q.hom.toAlgHom (decompose U.obj.deg a 0 : U.obj.carrier) = _
      rw [decompose_of_mem_same _ ha]
    · rw [G.classZero_of_ne hm ha, map_zero]
      exact (eq_zero_of_mem_degreeZeroDeg hm (q.hom.map_mem ha)).symm

variable [Algebra ℚ k] {A : Type u} [CommRing A] [Algebra k A]

/-- **Cells killing a regular sequence give a model of the quotient.** -/
theorem isHomologyBijective_chartCells {q : U ⟶ ofAlgebra k B} (hq : IsHomologyBijective q)
    {n : ℕ} (t : Fin n → U.zeroCycles)
    (hreg : Sequence.IsWeaklyRegular B (List.ofFn fun j => cycleValue q (t j)))
    (ε : B →ₐ[k] A) (hε : Function.Surjective ε)
    (hker : RingHom.ker ε = Ideal.span (Set.range fun j => cycleValue q (t j)))
    {f : (chartCells t).total ⟶ ofAlgebra k A}
    (hf : ∀ u, f.hom.toAlgHom ((chartCells t).incl.hom.toAlgHom u) = ε (q.hom.toAlgHom u)) :
    IsHomologyBijective f := by
  classical
  let E := chartCells t
  let χ := cycleValue q
  have hχ : ∀ j, χ (t j) = cycleValue q (t j) := fun _ => rfl
  refine ⟨fun y _ => ?_, fun a hda ⟨b, hb⟩ => ?_⟩
  · obtain ⟨x, rfl⟩ := hε y
    obtain ⟨z, rfl⟩ := surjective_cycleValue hq x
    refine ⟨E.incl.hom.toAlgHom z.1, 0, ?_, ?_⟩
    · rw [← E.incl.hom.map_d, z.2.2, map_zero]
    · rw [map_zero, add_zero, hf]
      rfl
  · -- the cells one after the other
    let lz : List U.zeroCycles := List.ofFn t
    have hlen : lz.length = n := List.length_ofFn
    have hmap : lz.map χ = List.ofFn fun j => cycleValue q (t j) := List.map_ofFn ..
    have hI : ∀ l : List U.zeroCycles, (⊥ ⊔ Ideal.ofList l).map χ = Ideal.ofList (l.map χ) := by
      intro l
      rw [bot_sup_eq]
      exact Ideal.map_ofList χ.toRingHom l
    have hquot := isHomologyQuotient_adjoinAlong lz (isHomologyQuotient_id (A := U))
      fun i hi m z hz hzF => by
        rcases eq_or_ne m 0 with rfl | hm
        · let z' : U.zeroCycles := ⟨z, hz.1, hz.2⟩
          refine mem_relationCycles_of_cycleValue_mem hq z' ?_
          have h₁ : χ z' * χ lz[i] ∈ (⊥ ⊔ Ideal.ofList (lz.take i)).map χ := by
            have := map_mem_of_mem_relationCycles q hzF
            rwa [map_mul] at this
          rw [hI, List.map_take, hmap] at h₁ ⊢
          have hi' : i < (List.ofFn fun j => cycleValue q (t j)).length := by
            rw [List.length_ofFn, ← hlen]; exact hi
          have hget : (List.ofFn fun j => cycleValue q (t j))[i] = χ lz[i] := by
            simp only [lz, List.getElem_ofFn, hχ]
          have hr := hreg.regular_mod_prev i hi'
          rw [(Submodule.quotEquivOfEq _ _ (Ideal.mul_top _)).isSMulRegular_congr _,
            isSMulRegular_iff_right_eq_zero_of_smul] at hr
          refine Ideal.Quotient.eq_zero_iff_mem.1 (hr (Ideal.Quotient.mk _ (χ z')) ?_)
          show Ideal.Quotient.mk _ ((List.ofFn fun j => cycleValue q (t j))[i] * χ z') = 0
          rw [Ideal.Quotient.eq_zero_iff_mem, hget, mul_comm]
          exact h₁
        · exact boundaries_le_relationCycles _ _ (mem_homogeneousBoundaries_of_map_eq_zero hq hz
            (eq_zero_of_mem_degreeZeroDeg hm (q.hom.map_mem hz.1)))
    obtain ⟨ι, Y, hι, hY, hdesc, -⟩ := exists_oddCells lz (𝟙 U)
    rw [Category.id_comp] at hι
    let C := (adjoinAlong lz (𝟙 U)).1
    let u : E.total ⟶ C := CellExtension.liftCycles _ _ _ _ ι
      (y := fun j => (Y (j.down.cast hlen.symm)).1)
      (fun j => by simp) fun j => by
        rw [hY, hι]
        simp [lz]
    obtain ⟨v, hv, hvY⟩ := hdesc E.incl
      (fun i => ⟨E.gen (ULift.up (i.cast hlen)),
        show _ ∈ E.total.obj.deg ((1 : ℕ) : ℤ) from E.gen_mem (ULift.up (i.cast hlen))⟩)
      fun i => by
        refine (CellExtension.ofCycles_d_gen _ _ _ _ (ULift.up (i.cast hlen))).trans ?_
        show E.incl.hom.toAlgHom (t (i.cast hlen)).1 = E.incl.hom.toAlgHom (lz.get i).1
        simp [lz]
        rfl
    have huv : u ≫ v = 𝟙 E.total := CellExtension.hom_ext
      (by rw [← Category.assoc, CellExtension.incl_liftCycles, hv, Category.comp_id])
      fun j => by
        show v.hom.toAlgHom (u.hom.toAlgHom (E.gen j)) = E.gen j
        rw [CellExtension.liftCycles_gen, hvY]
        rfl
    -- degree by degree
    have hvu : ∀ x, v.hom.toAlgHom (u.hom.toAlgHom x) = x := fun x =>
      congrArg (fun g : E.total ⟶ E.total => g.hom.toAlgHom x) huv
    have hfd : ∀ x, f.hom.toAlgHom (E.total.obj.d x) = 0 := fun x => f.hom.map_d x
    have key : ∀ m : ℤ, ∃ c, E.total.obj.d c = (decompose E.total.obj.deg a m : E.total.obj.carrier) := by
      intro m
      set am : E.total.obj.carrier := (decompose E.total.obj.deg a m : E.total.obj.carrier)
      have hdm : E.total.obj.d am = 0 := by
        simp only [am]
        rw [d_decompose, hda, decompose_zero]
        rfl
      have hfm : f.hom.toAlgHom am = 0 := by
        simp only [am]
        rw [map_decompose, ← hb]
        show ((decompose (ofAlgebra k A).obj.deg (0 : A) m : A)) = 0
        rw [decompose_zero]
        rfl
      have hua : u.hom.toAlgHom am ∈ homogeneousCycles C m :=
        ⟨u.hom.map_mem (SetLike.coe_mem _), by
          show C.obj.d _ = 0
          rw [← u.hom.map_d, hdm, map_zero]⟩
      obtain ⟨z, hz, w, hw, hzw⟩ := hquot.surjective m _ hua
      have hbd : u.hom.toAlgHom am ∈ homogeneousBoundaries C m := by
        rw [← sub_add_cancel (u.hom.toAlgHom am) (ι.hom.toAlgHom z)]
        refine add_mem ⟨w, hw, by rw [hι]; exact hzw⟩ ?_
        rw [hι]
        refine (hquot.mem_boundaries_iff m z hz).2 ?_
        rcases eq_or_ne m 0 with rfl | hm
        · refine mem_relationCycles_of_cycleValue_mem hq ⟨z, hz.1, hz.2⟩ ?_
          rw [hI, hmap]
          have h₂ : ε (q.hom.toAlgHom z) = 0 := by
            rw [← hf, ← hv]
            show f.hom.toAlgHom (v.hom.toAlgHom (ι.hom.toAlgHom z)) = 0
            have : ι.hom.toAlgHom z = u.hom.toAlgHom am - C.obj.d w := by
              rw [hzw, sub_sub_cancel, hι]
            rw [this, map_sub, map_sub, hvu, hfm, v.hom.map_d, hfd, sub_zero]
          have : q.hom.toAlgHom z ∈ RingHom.ker ε := RingHom.mem_ker.2 h₂
          rw [hker] at this
          rwa [Ideal.ofList, show {r | r ∈ List.ofFn fun j => cycleValue q (t j)} =
            Set.range fun j => cycleValue q (t j) from Set.ext fun r => List.mem_ofFn]
        · exact boundaries_le_relationCycles _ _ (mem_homogeneousBoundaries_of_map_eq_zero hq hz
            (eq_zero_of_mem_degreeZeroDeg hm (q.hom.map_mem hz.1)))
      obtain ⟨c, -, hc⟩ := hbd
      exact ⟨v.hom.toAlgHom c, by rw [← v.hom.map_d, hc, hvu]⟩
    choose c hc using key
    exact ⟨∑ m ∈ (decompose E.total.obj.deg a).support, c m, by
      rw [map_sum, Finset.sum_congr rfl fun m _ => hc m, sum_support_decompose]⟩

end DerivedGeometry.SupportConditions
