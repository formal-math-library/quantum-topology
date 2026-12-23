/-
The Frobenius algebra of the unknot in the graded lasagna algebra of colourings.
-/
import Canon.Lasagna.KhovanovTheory.Witnesses.DottedSurface
import Canon.Lasagna.KhovanovTheory.Witnesses.GradedTheory
import Canon.Lemmas.FloerLinks.CabledHomology.ColouringCap
import Canon.Lemmas.Lasagna.EmptyLink
import Canon.Lemmas.Lasagna.WeightedColouring.Dots

/-!
# The Frobenius algebra of the unknot

In the graded lasagna algebra of colourings with two colours the homology of the round unknot is the
Frobenius algebra of dual numbers: the constant `1` has quantum degree `-1` and the colour, as a
function of the colourings, quantum degree `1`.

## Main definitions and results

* `Lasagna.unknotReading`: the isomorphism with the dual numbers.
* `Lasagna.isFrobeniusReading_unknotReading`.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set AlgebraicTopology StatementNotions KhovanovStudies.LasagnaOne
open FloerLinks.ColouringTheory

noncomputable section

namespace Lasagna

instance connectedSpace_roundUnknot : ConnectedSpace roundUnknot.carrier :=
  isConnected_iff_connectedSpace.1 ⟨isPreconnected_roundUnknot.2, isPreconnected_roundUnknot.1⟩

theorem componentCount_roundUnknot : componentCount roundUnknot = 1 :=
  Nat.card_unique

/-- The unknot has two colourings. -/
theorem unknotColouring_cases (c : LocallyConstant roundUnknot.carrier (ZMod 2)) :
    c = 0 ∨ c = 1 := by
  obtain ⟨p⟩ : Nonempty roundUnknot.carrier := inferInstance
  have h : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have hc := fun q => c.isLocallyConstant.apply_eq_of_preconnectedSpace q p
  exact (h (c p)).imp (fun h => LocallyConstant.ext fun q => (hc q).trans h)
    fun h => LocallyConstant.ext fun q => (hc q).trans h

/-- All functions of the colourings of the unknot have degree less than two. -/
theorem mem_lowDegree_two (f : ColourFunction roundUnknot) : f ∈ lowDegree _ 2 := by
  refine mem_lowDegree_succ.2 fun v => mem_lowDegree_one.2 fun x => ?_
  have h11 : (1 : LocallyConstant roundUnknot.carrier (ZMod 2)) + 1 = 0 := ZModModule.add_self 1
  rcases unknotColouring_cases v with rfl | rfl <;> rcases unknotColouring_cases x with rfl | rfl
  · rfl
  · simp
  · rfl
  · rw [h11, zero_add, CharTwo.sub_eq_add, CharTwo.sub_eq_add, add_comm]

/-- The functions of quantum degree at most `p.2`. -/
theorem colourPart_roundUnknot (p : ℤ × ℤ) : colourPart roundUnknot p =
    if p.1 = 0 then lowDegree _ ((p.2 + 1) / 2 + 1).toNat else ⊥ := by
  rw [colourPart, componentCount_roundUnknot, Nat.cast_one]

/-- Outside the bidegrees `(0, -1)` and `(0, 1)` there are no classes. -/
theorem colourClass_eq_zero {p : ℤ × ℤ} (h₀ : p ≠ (0, -1)) (h₁ : p ≠ (0, 1))
    (x : ColourClass roundUnknot p) : x = 0 := by
  obtain ⟨f, hf, rfl⟩ := exists_colourSymbol_eq x
  rw [colourSymbol_eq_zero_iff hf]
  rw [colourPart_roundUnknot] at hf ⊢
  obtain ⟨h, j⟩ := p
  by_cases hh : h = 0
  · subst hh
    rw [if_pos rfl] at hf
    rw [if_pos (by simp)]
    have hj : j ≠ -1 ∧ j ≠ 1 := by simpa using And.intro h₀ h₁
    by_cases h3 : 1 < j
    · exact lowDegree_mono (by simp; omega) (mem_lowDegree_two f)
    · refine lowDegree_mono ?_ hf
      simp
      omega
  · rw [if_neg hh] at hf
    rw [(Submodule.mem_bot _).1 hf]
    exact zero_mem _

/-- The dual number that a function of the colourings of the unknot stands for in a bidegree: the
value at the colour `0` in `(0, -1)`, and in `(0, 1)` the difference of the two values times
`ε`. -/
def unknotLabel (p : ℤ × ℤ) : ColourFunction roundUnknot →ₗ[ZMod 2] DualNumber (ZMod 2) :=
  let v (c : LocallyConstant roundUnknot.carrier (ZMod 2)) :
      ColourFunction roundUnknot →ₗ[ZMod 2] ZMod 2 := LinearMap.proj c
  if p = (0, -1) then (v 0).smulRight 1
  else if p = (0, 1) then (v 1 - v 0).smulRight DualNumber.eps
  else 0

variable {p : ℤ × ℤ} {f : ColourFunction roundUnknot}

theorem unknotLabel_apply (p : ℤ × ℤ) (f : ColourFunction roundUnknot) : unknotLabel p f =
    if p = (0, -1) then f 0 • 1 else if p = (0, 1) then (f 1 - f 0) • DualNumber.eps else 0 := by
  unfold unknotLabel
  split_ifs <;> rfl

/-- The dual number depends on the class only. -/
theorem unknotLabel_eq_zero (hf : f ∈ colourPart roundUnknot (p - (0, 1))) :
    unknotLabel p f = 0 := by
  rw [colourPart_roundUnknot] at hf
  rw [unknotLabel_apply]
  split_ifs with h₀ h₁
  · subst h₀
    have h : f = 0 := mem_lowDegree_zero.1 hf
    rw [h, Pi.zero_apply, zero_smul]
  · subst h₁
    have h : f ∈ lowDegree _ 1 := hf
    rw [mem_lowDegree_one.1 h 1, sub_self, zero_smul]
  · rfl

/-- The dual number of a class. -/
def classLabel (p : ℤ × ℤ) : ColourClass roundUnknot p →ₗ[ZMod 2] DualNumber (ZMod 2) :=
  unknotLabel p ∘ₗ colourLift roundUnknot p

theorem classLabel_symbol (hf : f ∈ colourPart roundUnknot p) :
    classLabel p (colourSymbol roundUnknot p f) = unknotLabel p f := by
  rw [← sub_eq_zero]
  exact (map_sub (unknotLabel p) _ _).symm.trans (unknotLabel_eq_zero
    ((colourSymbol_eq_iff (colourLift_mem _) hf).1 (colourSymbol_lift _)))

/-- The colour of the unknot as a function of its colourings. -/
def dotFunction : ColourFunction roundUnknot := fun c =>
  c (Classical.arbitrary roundUnknot.carrier)

theorem smul_one_mem (a : ZMod 2) :
    a • (1 : ColourFunction roundUnknot) ∈ colourPart roundUnknot (0, -1) := by
  rw [colourPart_roundUnknot]
  exact mem_lowDegree_one.2 fun _ => rfl

theorem mem_colourPart_one (f : ColourFunction roundUnknot) :
    f ∈ colourPart roundUnknot (0, 1) := by
  rw [colourPart_roundUnknot]
  exact mem_lowDegree_two f

/-- The class of a dual number. -/
def unknotClass : DualNumber (ZMod 2) →ₗ[ZMod 2] ⨁ p, ColourClass roundUnknot p :=
  DirectSum.lof _ _ (ColourClass roundUnknot) (0, -1) ∘ₗ colourSymbol roundUnknot (0, -1) ∘ₗ
      (LinearMap.toSpanSingleton (ZMod 2) (ColourFunction roundUnknot) 1).comp
        (TrivSqZeroExt.fstHom (ZMod 2) (ZMod 2) (ZMod 2)).toLinearMap +
    DirectSum.lof _ _ (ColourClass roundUnknot) (0, 1) ∘ₗ colourSymbol roundUnknot (0, 1) ∘ₗ
      (LinearMap.toSpanSingleton (ZMod 2) (ColourFunction roundUnknot) dotFunction).comp
        (TrivSqZeroExt.sndHom (ZMod 2) (ZMod 2))

theorem unknotClass_apply (z : DualNumber (ZMod 2)) : unknotClass z =
    DirectSum.of (ColourClass roundUnknot) (0, -1) (colourSymbol roundUnknot (0, -1) (z.fst • 1)) +
      DirectSum.of (ColourClass roundUnknot) (0, 1)
        (colourSymbol roundUnknot (0, 1) (z.snd • dotFunction)) := rfl

theorem dotFunction_values : dotFunction 0 = 0 ∧ dotFunction 1 = 1 := ⟨rfl, rfl⟩

/-- **The homology of the unknot is the algebra of dual numbers.** -/
def unknotReading : DualNumber (ZMod 2) ≃ₗ[ZMod 2] ⨁ p, ColourClass roundUnknot p :=
  LinearEquiv.ofLinearMap unknotClass (DirectSum.toModule (ZMod 2) (ℤ × ℤ) _ classLabel)
    (DirectSum.linearMap_ext _ fun p => LinearMap.ext fun x => by
      obtain ⟨f, hf, rfl⟩ := exists_colourSymbol_eq x
      rw [LinearMap.comp_apply, LinearMap.comp_apply, DirectSum.toModule_lof,
        classLabel_symbol hf, unknotLabel_apply, unknotClass_apply]
      split_ifs with h₀ h₁
      · subst h₀
        have h : (f 0 • (1 : DualNumber (ZMod 2))).fst • (1 : ColourFunction roundUnknot) = f := by
          rw [colourPart_roundUnknot] at hf
          funext c
          simpa using (mem_lowDegree_one.1 hf c).symm
        rw [h, show (f 0 • (1 : DualNumber (ZMod 2))).snd = 0 by simp, zero_smul, map_zero,
          map_zero, add_zero]
        rfl
      · subst h₁
        have h : colourSymbol roundUnknot (0, 1) (((f 1 - f 0) • (DualNumber.eps :
            DualNumber (ZMod 2))).snd • dotFunction) = colourSymbol roundUnknot (0, 1) f := by
          refine (colourSymbol_eq_iff (mem_colourPart_one _) hf).2 ?_
          rw [colourPart_roundUnknot]
          refine mem_lowDegree_one.2 fun c => ?_
          rcases unknotColouring_cases c with rfl | rfl
          · rfl
          · simp [dotFunction_values]
        rw [h, show ((f 1 - f 0) • (DualNumber.eps : DualNumber (ZMod 2))).fst = 0 by simp,
          zero_smul, map_zero, map_zero, zero_add]
        rfl
      · rw [colourClass_eq_zero h₀ h₁ (colourSymbol _ p f)]
        simp)
    (LinearMap.ext fun z => by
      rw [LinearMap.comp_apply, unknotClass_apply, map_add, ← DirectSum.lof_eq_of (ZMod 2),
        ← DirectSum.lof_eq_of (ZMod 2), DirectSum.toModule_lof, DirectSum.toModule_lof,
        classLabel_symbol (smul_one_mem _), classLabel_symbol (mem_colourPart_one _),
        unknotLabel_apply, unknotLabel_apply]
      ext <;> simp [dotFunction_values])

/-- Its inverse is the dual number of a class. -/
theorem unknotReading_symm_of (x : ColourClass roundUnknot p) :
    unknotReading.symm (DirectSum.of (ColourClass roundUnknot) p x) = classLabel p x :=
  DirectSum.toModule_lof _ _ _

/-- On a connected surface that bounds the unknot the sum over the colourings is the product. -/
theorem stateSum_of_connectedSpace_unknot {ι : Type} [Fintype ι]
    (E : Diagram (fun _ : ι => roundUnknot) roundUnknot) [ConnectedSpace E.surface.carrier]
    (u : ι → ColourFunction roundUnknot) : stateSum E u = ∏ i, u i := by
  funext c
  obtain ⟨p⟩ : Nonempty roundUnknot.carrier := inferInstance
  have hc (f g : LocallyConstant roundUnknot.carrier (ZMod 2)) (h : f p = g p) : f = g :=
    LocallyConstant.ext fun q => (f.isLocallyConstant.apply_eq_of_preconnectedSpace q p).trans
      (h.trans (g.isLocallyConstant.apply_eq_of_preconnectedSpace p q))
  have h : extensions E c = {LocallyConstant.const _ (c p)} := by
    refine Finset.eq_singleton_iff_unique_mem.2 ⟨(mem_extensions E).2 (hc _ _ rfl), fun f hf => ?_⟩
    refine LocallyConstant.ext fun x => (f.isLocallyConstant.apply_eq_of_preconnectedSpace x
      ⟨_, mapsTo_out E p.2⟩).trans ?_
    exact LocallyConstant.congr_fun ((mem_extensions E).1 hf) p
  rw [stateSum, h, Finset.sum_singleton, Finset.prod_apply]
  exact Finset.prod_congr rfl fun i _ => congrArg (u i) (hc _ _ rfl)

/-- Functions of quantum degree `-1` are constant. -/
theorem apply_one_eq_apply_zero (hp : p = (0, -1)) (hf : f ∈ colourPart roundUnknot p) :
    f 1 = f 0 := by
  subst hp
  rw [colourPart_roundUnknot] at hf
  exact mem_lowDegree_one.1 hf 1

/-- **The product.**  A flat disc with two dots multiplies. -/
theorem classLabel_disc (E : Diagram (fun _ : Bool => roundUnknot) roundUnknot)
    (hE : E.HasDots dotDisc) (d : Bool → ℤ × ℤ) (x : ∀ b, ColourClass roundUnknot (d b)) :
    classLabel _ (colourEvaluation E d x) =
      classLabel (d false) (x false) * classLabel (d true) (x true) := by
  have hdisc : Convex ℝ dotDisc := fun x hx y hy a b ha hb hab =>
    ⟨mem_closedBall_zero_iff.1 (convex_closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1
      (mem_closedBall_zero_iff.2 hx.1) (mem_closedBall_zero_iff.2 hy.1) ha hb hab),
      by simp [hx.2.1, hy.2.1], by simp [hx.2.2, hy.2.2]⟩
  have : PreconnectedSpace E.surface.carrier :=
    Subtype.preconnectedSpace (hE.isPreconnected hdisc.isPreconnected)
  have : ConnectedSpace E.surface.carrier :=
    ⟨⟨_, mapsTo_out E (Subtype.prop (Classical.arbitrary roundUnknot.carrier))⟩⟩
  have hq : E.surface.degree 2 d = d false + d true + (0, 1) := by
    have h := (DotSlide.eulerCharacteristic_flatDisc).symm.trans
      (hE.eulerCharacteristic_eq finTwoEquiv)
    have h' : eulerCharacteristic E.surface.carrier = -1 := by
      push_cast at h
      omega
    rw [Surface.degree, h', Fintype.sum_bool, add_comm (d true)]
    rfl
  by_cases h0 : ∃ b, x b = 0
  · obtain ⟨b, hb⟩ := h0
    rw [MultilinearMap.map_coord_zero _ b hb, map_zero]
    cases b <;> simp [hb]
  rw [not_exists] at h0
  rw [colourEvaluation_apply, classLabel_symbol (stateSum_mem_colourPart E fun b =>
    colourLift_mem (x b)), stateSum_of_connectedSpace_unknot, Fintype.prod_bool, hq]
  have hd (b : Bool) : d b = (0, -1) ∧ colourLift _ _ (x b) 1 = colourLift _ _ (x b) 0 ∨
      d b = (0, 1) := by
    by_cases h : d b = (0, -1)
    · exact Or.inl ⟨h, apply_one_eq_apply_zero h (colourLift_mem (x b))⟩
    · exact Or.inr (not_not.1 fun h' => h0 b (colourClass_eq_zero h h' _))
  show _ = unknotLabel (d false) (colourLift _ _ (x false)) *
    unknotLabel (d true) (colourLift _ _ (x true))
  have hf := hd false
  have hg := hd true
  generalize colourLift _ _ (x false) = f at hf ⊢
  generalize colourLift _ _ (x true) = g at hg ⊢
  simp only [unknotLabel_apply, Pi.mul_apply]
  rcases hf with ⟨h, h'⟩ | h <;> rcases hg with ⟨k, k'⟩ | k <;> rw [h, k]
  · ext <;> simp
  · ext <;> simp [h']
    ring
  · ext <;> simp [k']
    ring
  · ext <;> simp

/-- **The counit.**  A round sphere with one dot is the counit. -/
theorem of_colourEvaluation_sphere {O : SphereLink} (E : Diagram (fun _ : Unit => roundUnknot) O)
    (Z : Diagram (fun e : Empty => (e.elim : SphereLink)) O)
    (hE : E.HasDots {x | ‖x‖ = 1 / 2 ∧ x 3 = 0}) (hZ : Z.surface.carrier = ∅) (p : ℤ × ℤ)
    (x : ColourClass roundUnknot p) :
    DirectSum.of (ColourClass O) _ (colourEvaluation E (fun _ => p) fun _ => x) =
      (classLabel p x).snd •
        DirectSum.of (ColourClass O) _ (colourEvaluation Z (fun e => e.elim) fun e => e.elim) := by
  have hO : O.carrier = ∅ := by
    have h := Z.crosses_standard'.1
    rw [hZ, empty_inter] at h
    exact image_eq_empty.1 h.symm
  obtain rfl : O = emptySphereLink := (OrientedFramedLink.eq_empty_iff_carrier_eq_empty O).2 hO
  have hcap : E.IsCap := ⟨hE.1 (), hE.2.trans (congrArg _ (iSup_unique _))⟩
  have := hcap.connectedSpace
  have : IsEmpty emptySphereLink.carrier := isEmpty_coe_sort.2 hO
  have : IsEmpty Z.surface.carrier := isEmpty_coe_sort.2 hZ
  by_cases hx : x = 0
  · rw [MultilinearMap.map_coord_zero _ () hx, hx, map_zero, map_zero, TrivSqZeroExt.snd_zero,
      zero_smul]
  have hE' : stateSum E (fun _ => colourLift roundUnknot p x) =
      (colourLift roundUnknot p x 1 - colourLift roundUnknot p x 0) • 1 := by
    funext c
    refine (stateSum_of_connectedSpace E _ c).trans ((Fin.sum_univ_two _).trans ?_)
    rw [CharTwo.sub_eq_add, add_comm]
    exact (mul_one _).symm
  have hZ' (u : ∀ e : Empty, ColourFunction e.elim) : stateSum Z u = 1 :=
    funext fun c => stateSum_of_isEmpty Z u c
  have hq : E.surface.degree 2 (fun _ : Unit => p) = p - (0, 1) := by
    simp [Surface.degree, hcap.eulerCharacteristic_eq_one, sub_eq_add_neg]
  have hq' : Z.surface.degree 2 (fun e : Empty => (e.elim : ℤ × ℤ)) = 0 := by
    simp [Surface.degree, eulerCharacteristic_of_isEmpty]
  rw [colourEvaluation_apply, colourEvaluation_apply, hE', hZ']
  show _ = (unknotLabel p (colourLift roundUnknot p x)).snd • _
  by_cases h₀ : p = (0, -1)
  · rw [apply_one_eq_apply_zero h₀ (colourLift_mem x), sub_self, zero_smul, map_zero, map_zero,
      unknotLabel_apply, if_pos h₀]
    simp
  obtain rfl : p = (0, 1) := not_not.1 fun h => hx (colourClass_eq_zero h₀ h x)
  rw [of_colourSymbol (hq.trans (hq'.trans (by rfl)).symm), unknotLabel_apply, if_neg h₀,
    if_pos rfl, ← DirectSum.lof_eq_of (ZMod 2), map_smul, map_smul, DirectSum.lof_eq_of]
  simp

/-- The empty surface is not zero. -/
theorem colourEvaluation_ne_zero
    (Z : Diagram (fun e : Empty => (e.elim : SphereLink)) emptySphereLink)
    (hZ : Z.surface.carrier = ∅) : colourEvaluation Z (fun e => e.elim) (fun e => e.elim) ≠ 0 := by
  have hO : emptySphereLink.carrier = ∅ := image_empty _
  have : IsEmpty emptySphereLink.carrier := isEmpty_coe_sort.2 hO
  have : IsEmpty Z.surface.carrier := isEmpty_coe_sort.2 hZ
  have hc : componentCount emptySphereLink = 0 := by
    have : IsEmpty (ConnectedComponents emptySphereLink.carrier) :=
      ⟨fun c => by obtain ⟨x, -⟩ := ConnectedComponents.surjective_coe c; exact isEmptyElim x⟩
    exact Nat.card_of_isEmpty
  have hq : Z.surface.degree 2 (fun e : Empty => (e.elim : ℤ × ℤ)) = 0 := by
    simp [Surface.degree, eulerCharacteristic_of_isEmpty]
  intro h
  rw [colourEvaluation_apply] at h
  have h1 := (colourSymbol_eq_zero_iff (stateSum_mem_colourPart Z fun e => e.elim)).1 h
  rw [hq, colourPart, hc] at h1
  have h2 := congrFun (mem_lowDegree_zero.1 h1) 0
  rw [stateSum_of_isEmpty] at h2
  exact one_ne_zero h2

/-- **The unknot has the Frobenius algebra of dual numbers.** -/
theorem isFrobeniusReading_unknotReading : Theory.IsFrobeniusReading (A := gradedColourTheory)
    (U := roundUnknot) unknotReading := by
  refine ⟨⟨colourSymbol roundUnknot (0, -1) 1, ?_⟩,
    ⟨colourSymbol roundUnknot (0, 1) dotFunction, ?_⟩,
    fun E hE _ d x => ?_, fun O E Z hE hZ p x => ?_⟩
  · refine (unknotReading_symm_of _).trans ((classLabel_symbol ?_).trans ?_)
    · simpa using smul_one_mem 1
    · rw [unknotLabel_apply, if_pos rfl]
      exact one_smul _ _
  · refine (unknotReading_symm_of _).trans ((classLabel_symbol (mem_colourPart_one _)).trans ?_)
    rw [unknotLabel_apply, if_neg (by decide), if_pos rfl, dotFunction_values.1,
      dotFunction_values.2, sub_zero]
    exact one_smul _ _
  · refine (unknotReading_symm_of _).trans ((classLabel_disc E hE d x).trans ?_)
    exact (congrArg₂ _ (unknotReading_symm_of _) (unknotReading_symm_of _)).symm
  · refine (of_colourEvaluation_sphere E Z hE hZ p x).trans ?_
    exact (congrArg (fun z : DualNumber (ZMod 2) => z.snd • _) (unknotReading_symm_of x)).symm

end Lasagna

end
