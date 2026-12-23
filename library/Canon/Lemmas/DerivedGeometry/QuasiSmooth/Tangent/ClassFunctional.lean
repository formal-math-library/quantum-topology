import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Differentials.HomotopyInverse
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.LinearFibre
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.PerfectCriterion.NullHomotopy

/-!
# Maps of degree `-1` out of differentials of amplitude `[0, 1]`

Let `f : A → B` be a map of semifree algebras.  A map `Ω_A → B` has on each generator of `A` the
class in `H₀(B)` of its value, and these classes, extended semilinearly to the linear complex,
give the classes of its values on all differentials.  When the linear complex of `A` is exact
above degree one, with contractions, the homotopy classes of maps of degree `-1` are the
families of classes on the generators of degree one that kill the linear differential, modulo
those coming from degree zero.

* `DerivedGeometry.classValue`: the classes of the values;
* `DerivedGeometry.exists_homotopy_classValue`: null homotopies with prescribed values;
* `DerivedGeometry.mem_homBoundaries_of_classValue`: the null homotopic maps;
* `DerivedGeometry.exists_homCycles_classValue`: every such family comes from a map.
-/

universe u

open CategoryTheory DirectSum CommDGAlgCat

namespace DerivedGeometry

open DGModule SemifreeModule FreeGenerators DG

attribute [local instance] FreeGenerators.order

variable {k : Type u} [CommRing k] [Algebra ℚ k] {A B : CommDGAlgCat.{u} k}
  (GA : FreeGenerators A) (GB : FreeGenerators B) (f : A ⟶ B)

/-- The target of the maps: `B` as a module over `A`. -/
abbrev valueModule : DGModule A.obj :=
  (DGModule.self B.obj).restrictScalars f.hom

/-- The classes of the values of a map on the differentials of the generators. -/
noncomputable def classValue (g : (differentials A).carrier →+ B.obj.carrier) (i : GA.Index) :
    B.zeroHomology :=
  GB.classZero (g (universalDerivation A (GA.gen i)))

/-- The semilinear extension to the linear complex of classes given on the generators. -/
noncomputable def evalValues (φ : GA.Index → B.zeroHomology) :
    GA.LinearModule →ₛₗ[(mapZeroHomology f).toRingHom] B.zeroHomology :=
  (Finsupp.linearCombination B.zeroHomology φ).comp
    (Amplitude.push (mapZeroHomology f).toRingHom)

omit [Algebra ℚ k] in
theorem evalValues_single (φ : GA.Index → B.zeroHomology) (i : GA.Index) (c : A.zeroHomology) :
    evalValues GA f φ (Finsupp.single i c) = mapZeroHomology f c * φ i := by
  rw [evalValues, LinearMap.comp_apply, Amplitude.push_single, Finsupp.linearCombination_single,
    smul_eq_mul]
  rfl

omit [Algebra ℚ k] in
theorem evalValues_add (φ φ' : GA.Index → B.zeroHomology) (z : GA.LinearModule) :
    evalValues GA f (φ + φ') z = evalValues GA f φ z + evalValues GA f φ' z := by
  induction z using Finsupp.induction_linear with
  | zero => rw [LinearMap.map_zero, LinearMap.map_zero, LinearMap.map_zero, add_zero]
  | add p q hp hq =>
    rw [map_add, map_add, map_add, hp, hq]
    abel
  | single i c =>
    rw [evalValues_single, evalValues_single, evalValues_single, Pi.add_apply, mul_add]

omit [Algebra ℚ k] in
theorem evalValues_zero (z : GA.LinearModule) : evalValues GA f 0 z = 0 := by
  simpa using (evalValues_add GA f 0 0 z).symm

omit [Algebra ℚ k] in
theorem evalValues_neg (φ : GA.Index → B.zeroHomology) (z : GA.LinearModule) :
    evalValues GA f (-φ) z = -evalValues GA f φ z := by
  induction z using Finsupp.induction_linear with
  | zero => rw [LinearMap.map_zero, LinearMap.map_zero, neg_zero]
  | add p q hp hq => rw [map_add, map_add, hp, hq, neg_add]
  | single i c => rw [evalValues_single, evalValues_single, Pi.neg_apply, mul_neg]

omit [Algebra ℚ k] in
theorem evalValues_congr {φ φ' : GA.Index → B.zeroHomology} {z : GA.LinearModule}
    (h : ∀ i, z i ≠ 0 → φ i = φ' i) : evalValues GA f φ z = evalValues GA f φ' z := by
  rw [← z.sum_single, map_finsuppSum, map_finsuppSum]
  refine Finset.sum_congr rfl fun i hi => ?_
  show evalValues GA f φ (Finsupp.single i (z i)) = evalValues GA f φ' (Finsupp.single i (z i))
  rw [evalValues_single, evalValues_single, h i (Finsupp.mem_support_iff.1 hi)]

omit [Algebra ℚ k] in
/-- Along the identity the extension is the linear one. -/
theorem evalValues_id (φ : GA.Index → A.zeroHomology) (z : GA.LinearModule) :
    evalValues GA (𝟙 A) φ z = Finsupp.linearCombination A.zeroHomology φ z := by
  induction z using Finsupp.induction_linear with
  | zero => rw [LinearMap.map_zero, map_zero]
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | single i c =>
    obtain ⟨a, -, rfl⟩ := GA.exists_classZero_eq c
    rw [evalValues_single, Finsupp.linearCombination_single, smul_eq_mul,
      ← classZero_map GA GA (𝟙 A)]
    rfl

omit [Algebra ℚ k] in
/-- The class of the image of a combination of generators with given values. -/
theorem classZero_sum_mul (n : ℤ) (v : GA.Index → B.obj.carrier)
    (x : GA.Index →₀ A.obj.carrier) :
    GB.classZero (x.sum fun i c => f.hom.toAlgHom (Twist.twistPow A.obj n c) * v i) =
      evalValues GA f (fun i => GB.classZero (v i)) (x.mapRange GA.classZero (map_zero _)) := by
  induction x using Finsupp.induction_linear with
  | zero =>
    rw [Finsupp.sum_zero_index, Finsupp.mapRange_zero, map_zero, LinearMap.map_zero]
  | add p q hp hq =>
    rw [Finsupp.sum_add_index' (fun i => by rw [map_zero, map_zero, zero_mul])
      (fun i a b => by rw [map_add, map_add, add_mul]),
      Finsupp.mapRange_add (fun a b => map_add _ a b), map_add, map_add, hp, hq]
  | single i c =>
    rw [Finsupp.sum_single_index (by rw [map_zero, map_zero, zero_mul]), Finsupp.mapRange_single,
      evalValues_single, map_mul, classZero_map GB GA, GA.classZero_twistPow]

/-- The class of a value of the map with given values on the generators. -/
theorem classZero_homotopyOf (q : ℤ) (v : GA.Index → (valueModule f).carrier)
    (x : GA.Index →₀ A.obj.carrier) :
    GB.classZero (GA.homotopyOf q v x :) =
      evalValues GA f (fun i => GB.classZero (v i :)) (x.mapRange GA.classZero (map_zero _)) := by
  refine Eq.trans ?_ (classZero_sum_mul GA GB f (q + 1) (fun i => (v i :)) x)
  exact congrArg GB.classZero (Finsupp.liftAddHom_apply _ _)

/-- The linear part is the class of the partial derivatives. -/
theorem mapRange_classZero_partialD (r : A.obj.carrier) :
    (GA.partialD r).mapRange GA.classZero (map_zero _) = GA.linearPart r :=
  Finsupp.ext fun j => (Finsupp.mapRange_apply ..).trans (GA.classZero_partialD r j)

/-- The class of the value of a map on any differential. -/
theorem classZero_apply_universalDerivation {n : ℤ}
    {g : (differentials A).carrier →+ (valueModule f).carrier}
    (hg : g ∈ gradedHom (differentials A) (valueModule f) n) (r : A.obj.carrier) :
    GB.classZero (g (universalDerivation A r) :) =
      evalValues GA f (classValue GA GB g) (GA.linearPart r) := by
  rw [universalDerivation_eq_combineD GA, Finsupp.linearCombination_apply, map_finsuppSum,
    ← mapRange_classZero_partialD]
  simp only [map_smul_twist hg]
  exact classZero_sum_mul GA GB f n _ _

omit [Algebra ℚ k] in
/-- The classes of the values of a map of degree `-1` live on the generators of degree one. -/
theorem classValue_of_degree_ne {g : (differentials A).carrier →+ (valueModule f).carrier}
    {n : ℤ} (hg : g ∈ gradedHom (differentials A) (valueModule f) n) {i : GA.Index}
    (hi : (GA.degree i : ℤ) + n ≠ 0) : classValue GA GB g i = 0 :=
  GB.classZero_of_ne hi (hg.1 (universalDerivation_mem (GA.gen_mem i)))

/-- The classes of the values of a boundary. -/
theorem classValue_homD {n : ℤ} {s : (differentials A).carrier →+ (valueModule f).carrier}
    (hs : s ∈ gradedHom (differentials A) (valueModule f) n) (i : GA.Index) :
    classValue GA GB (homD (differentials A) (valueModule f) n s) i =
      -((n.negOnePow : ℤ) •
        evalValues GA f (classValue GA GB s) (GA.linearPart (A.obj.d (GA.gen i)))) := by
  show GB.classZero (homD (differentials A) (valueModule f) n s
    (universalDerivation A (GA.gen i)) :) = _
  rw [homD_apply, ← universalDerivation_d]
  refine (map_sub GB.classZero _ _).trans ?_
  rw [show GB.classZero ((valueModule f).d (s (universalDerivation A (GA.gen i))) :) = 0 from
    GB.classZero_d _, zero_sub, ← classZero_apply_universalDerivation GA GB f hs]
  exact congrArg (- ·) (map_zsmul GB.classZero _ _)

/-- The classes of the values of a cycle kill the linear differential. -/
theorem evalValues_classValue_linearPart_d {n : ℤ}
    (g : homCycles (differentials A) (valueModule f) n) (r : A.obj.carrier) :
    evalValues GA f (classValue GA GB g.1) (GA.linearPart (A.obj.d r)) = 0 := by
  rw [← classZero_apply_universalDerivation GA GB f g.2.1, universalDerivation_d]
  have h := d_apply_eq g (universalDerivation A r)
  have hd : g.1 ((differentials A).d (universalDerivation A r)) =
      (n.negOnePow : ℤ) • (valueModule f).d (g.1 (universalDerivation A r)) := by
    rw [h, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
  rw [hd]
  refine (map_zsmul GB.classZero _ _).trans ?_
  rw [show GB.classZero ((valueModule f).d (g.1 (universalDerivation A r)) :) = 0 from
    GB.classZero_d _, smul_zero]

omit [Algebra ℚ k] in
include GB in
/-- An element of degree zero of class zero is a boundary. -/
theorem exists_d_eq_of_classZero {z : (valueModule f).carrier} (hz : z ∈ (valueModule f).deg 0)
    (h : GB.classZero (z :) = 0) :
    ∃ w ∈ (valueModule f).deg 1, (valueModule f).d w = z := by
  obtain ⟨w, hw, e⟩ := (GB.classZero_eq_zero_iff hz).1 h
  exact ⟨w, hw, e⟩

/-- The inverse of the identification with the semifree module, as a cycle. -/
theorem ofDifferentials_mem_homCycles :
    GA.ofDifferentials.toLinearMap.toAddMonoidHom ∈
      homCycles (differentials A) GA.differentialsModule.toDGModule 0 :=
  mem_homCycles_of_hom _

/-- The differential of a generator, in coordinates. -/
theorem ofDifferentials_universalDerivation_gen (i : GA.Index) :
    GA.ofDifferentials.toLinearMap.toAddMonoidHom (universalDerivation A (GA.gen i)) =
      GA.basisElt i := by
  have h := GA.coordinates_smul_universalDerivation 1 (GA.gen i)
  rw [one_smul, one_smul, GA.partialD_gen] at h
  exact h

variable (hexact : Amplitude.IsExactAfterTensor GA)
  (hcontract : ∀ d, ∃ h : GA.linearPiece (d + 1) →ₗ[A.zeroHomology] GA.linearPiece (d + 2),
    ∀ z, GA.linearDiff (d + 1) (h (GA.linearDiff (d + 1) z)) = GA.linearDiff (d + 1) z)
include hexact hcontract

/-- **Null homotopies with prescribed values.** A cycle of degree `-1` whose classes on the
generators of degree one are the negatives of those of given elements of degree zero, composed
with the linear differential, has a null homotopy taking these values on the generators of
degree zero. -/
theorem exists_homotopy_classValue (g : homCycles (differentials A) (valueModule f) (-1))
    (u : GA.Index → (valueModule f).carrier)
    (hu : ∀ i, GA.degree i = 0 → u i ∈ (valueModule f).deg 0)
    (h : ∀ i, GA.degree i = 1 → classValue GA GB g.1 i =
      -evalValues GA f (fun j => GB.classZero (u j :)) (GA.linearPart (A.obj.d (GA.gen i)))) :
    ∃ s ∈ gradedHom (differentials A) (valueModule f) 0,
      homD (differentials A) (valueModule f) 0 s = g.1 ∧
        ∀ i, GA.degree i = 0 → s (universalDerivation A (GA.gen i)) = u i := by
  let g₁ : homCycles GA.differentialsModule.toDGModule (valueModule f) (-1) :=
    ⟨g.1.comp GA.toDifferentials.toLinearMap.toAddMonoidHom,
      comp_mem_homCycles (zero_add _) g.2 (mem_homCycles_of_hom GA.toDifferentials)⟩
  have hg₁ : ∀ i, g₁.1 (GA.basisElt i) = g.1 (universalDerivation A (GA.gen i)) := fun i =>
    congrArg g.1 ((Finsupp.linearCombination_single _ _ _).trans (one_smul _ _))
  let v₀ : GA.Index → (valueModule f).carrier := fun i => if GA.degree i = 0 then u i else
    (0 : B.obj.carrier)
  have hv₀ : ∀ i, v₀ i ∈ (valueModule f).deg (GA.degree i + (-1 + 1)) := fun i => by
    by_cases hi : GA.degree i = 0
    · rw [show v₀ i = u i from if_pos hi, hi]
      exact hu i hi
    · rw [show v₀ i = 0 from if_neg hi]
      exact zero_mem _
  -- the values on the generators of degree one
  have hstep : ∀ i, GA.degree i = 1 → ∃ w ∈ (valueModule f).deg 1, (valueModule f).d w =
      g₁.1 (GA.basisElt i) +
        GA.homotopyOf (-1) v₀ (GA.differentialsModule.differential i) := fun i hi => by
    refine exists_d_eq_of_classZero GB f (add_mem ?_ ?_) ?_
    · have h' := g₁.2.1.1 (GA.differentialsModule.gen i).mem
      rwa [show (GA.differentialsModule.gen i).degree = (GA.degree i : ℤ) from rfl, hi] at h'
    · have h' := (extendDeg_mem (F := GA.differentialsModule) (-1 + 1) hv₀).1
        (show GA.differentialsModule.differential i ∈
          GA.differentialsModule.toDGModule.deg ((GA.degree i : ℤ) - 1) from fun j =>
            GA.differentialsModule.differential_mem i j)
      rwa [hi] at h'
    · refine (map_add GB.classZero _ _).trans ?_
      rw [hg₁, show GB.classZero (g.1 (universalDerivation A (GA.gen i)) :) =
        classValue GA GB g.1 i from rfl, h i hi]
      refine (congrArg (-evalValues GA f (fun j => GB.classZero (u j :))
          (GA.linearPart (A.obj.d (GA.gen i))) + ·)
        ((classZero_homotopyOf GA GB f (-1) v₀ (GA.differentialsModule.differential i)).trans
          (congrArg _ (mapRange_classZero_partialD GA (A.obj.d (GA.gen i)))))).trans ?_
      refine (congrArg (-evalValues GA f (fun j => GB.classZero (u j :))
          (GA.linearPart (A.obj.d (GA.gen i))) + ·)
        (evalValues_congr GA f (φ' := fun j => GB.classZero (u j :)) fun j hj => ?_)).trans
          (neg_add_cancel _)
      have hj0 : GA.degree j = 0 := by
        by_contra hne
        exact hj (GA.linearPart_apply_eq_zero (A.obj.d_mem (GA.gen_mem i)) (by omega))
      exact congrArg GB.classZero (if_pos hj0)
  choose w hw hdw using hstep
  let v : GA.Index → (valueModule f).carrier := fun i =>
    if hi : GA.degree i = 1 then w i hi else v₀ i
  have hv : ∀ i, v i ∈ (valueModule f).deg (GA.degree i + (-1 + 1)) := fun i => by
    by_cases hi : GA.degree i = 1
    · simp only [v, dif_pos hi, hi]
      exact hw i hi
    · simp only [v, dif_neg hi]
      exact hv₀ i
  have hbelow : GA.IsHomotopyBelow g₁ 2 v := by
    refine ⟨hv, fun i hi => ?_⟩
    have hlow : GA.homotopyOf (-1) v (GA.differentialsModule.differential i) =
        GA.homotopyOf (-1) v₀ (GA.differentialsModule.differential i) :=
      extendDeg_congr _ _ fun j hj => dif_neg (by
        have := GA.differentialsModule.rank_lt i j hj
        change GA.degree j < GA.degree i at this
        omega)
    rw [homD_apply, GA.d_basisElt, hlow, GA.homotopyOf_gen,
      show ((-1 + 1 : ℤ).negOnePow : ℤ) = 1 by norm_num, one_smul]
    rcases Nat.lt_succ_iff.1 hi |>.eq_or_lt with hi1 | hi0
    · rw [show v i = w i hi1 from dif_pos hi1, hdw i hi1, add_sub_cancel_right]
    · have hi0 : GA.degree i = 0 := by omega
      have hδ : GA.differentialsModule.differential i = 0 := by
        show GA.partialD (A.obj.d (GA.gen i)) = 0
        rw [GA.eq_zero_of_neg (by omega : (GA.degree i : ℤ) - 1 < 0)
          (A.obj.d_mem (GA.gen_mem i)), map_zero]
      have hd : (valueModule f).d (v i) = 0 := by
        have hm := hv i
        rw [hi0] at hm
        exact GB.eq_zero_of_neg (by omega : (0 : ℤ) - 1 < 0) (B.obj.d_mem hm)
      have hg : g₁.1 (GA.basisElt i) = 0 := by
        have hm := g₁.2.1.1 (GA.differentialsModule.gen i).mem
        rw [show (GA.differentialsModule.gen i).degree = (GA.degree i : ℤ) from rfl, hi0] at hm
        exact GB.eq_zero_of_neg (by omega : ((0 : ℕ) : ℤ) + -1 < 0) hm
      rw [hd, hδ, hg, zero_sub, neg_eq_zero]
      exact map_zero _
  obtain ⟨s, hs, hsd, hsv⟩ := GA.exists_homotopy_extending g₁ hexact hcontract le_rfl hbelow
  refine ⟨s.comp GA.ofDifferentials.toLinearMap.toAddMonoidHom, ?_, ?_, fun i hi => ?_⟩
  · exact (by norm_num : (0 : ℤ) + (-1 + 1) = 0) ▸
      comp_mem_gradedHom hs (ofDifferentials_mem_homCycles GA).1
  · have hof : homD _ _ 0 GA.ofDifferentials.toLinearMap.toAddMonoidHom = 0 :=
      (ofDifferentials_mem_homCycles GA).2
    refine (homD_comp 0 0 s GA.ofDifferentials.toLinearMap.toAddMonoidHom).trans ?_
    rw [hof, show homD _ _ 0 s = g₁.1 from hsd, AddMonoidHom.comp_zero, smul_zero, add_zero]
    exact AddMonoidHom.ext fun x => congrArg g.1 (GA.combineD_coordinates x)
  · refine (congrArg s (ofDifferentials_universalDerivation_gen GA i)).trans ?_
    rw [hsv i (by omega)]
    exact (dif_neg (by omega)).trans (if_pos hi)

/-- **Null homotopic maps.** A cycle of degree `-1` whose classes on the generators of degree one
come from degree zero is a boundary. -/
theorem mem_homBoundaries_of_classValue (g : homCycles (differentials A) (valueModule f) (-1))
    (ψ : GA.Index → B.zeroHomology)
    (h : ∀ i, GA.degree i = 1 →
      classValue GA GB g.1 i = evalValues GA f ψ (GA.linearPart (A.obj.d (GA.gen i)))) :
    g.1 ∈ homBoundaries (differentials A) (valueModule f) (-1) := by
  choose u hu huψ using fun i => GB.exists_classZero_eq (-ψ i)
  obtain ⟨s, hs, hsd, -⟩ := exists_homotopy_classValue GA GB f hexact hcontract g u
    (fun i _ => hu i) fun i hi => by
      rw [h i hi, show (fun j => GB.classZero (u j :)) = -ψ from funext huψ, evalValues_neg,
        neg_neg]
  exact ⟨s, hs, hsd⟩

/-- **Existence of maps.** Classes on the generators of degree one that kill the linear
differential are those of a cycle of degree `-1`. -/
theorem exists_homCycles_classValue (φ : GA.Index → B.zeroHomology)
    (h₁ : ∀ i, GA.degree i ≠ 1 → φ i = 0)
    (h₂ : ∀ i, GA.degree i = 2 →
      evalValues GA f φ (GA.linearPart (A.obj.d (GA.gen i))) = 0) :
    ∃ g : homCycles (differentials A) (valueModule f) (-1), classValue GA GB g.1 = φ := by
  choose u hu huφ using fun i => GB.exists_classZero_eq (φ i)
  let v₁ : GA.Index → (valueModule f).carrier := fun i => if GA.degree i = 1 then u i else
    (0 : B.obj.carrier)
  have hv₁ : ∀ i, v₁ i ∈ (valueModule f).deg (GA.degree i + (-2 + 1)) := fun i => by
    by_cases hi : GA.degree i = 1
    · rw [show v₁ i = u i from if_pos hi, hi]
      exact hu i
    · rw [show v₁ i = 0 from if_neg hi]
      exact zero_mem _
  have hcl : ∀ i, GB.classZero (v₁ i :) = φ i := fun i => by
    by_cases hi : GA.degree i = 1
    · exact (congrArg GB.classZero (if_pos hi)).trans (huφ i)
    · exact (congrArg GB.classZero (if_neg hi)).trans ((map_zero _).trans (h₁ i hi).symm)
  have hstep : ∀ i, GA.degree i = 2 → ∃ w ∈ (valueModule f).deg 1, (valueModule f).d w =
      -GA.homotopyOf (-2) v₁ (GA.differentialsModule.differential i) := fun i hi => by
    refine exists_d_eq_of_classZero GB f (neg_mem ?_) ?_
    · have h' := (extendDeg_mem (F := GA.differentialsModule) (-2 + 1) hv₁).1
        (show GA.differentialsModule.differential i ∈
          GA.differentialsModule.toDGModule.deg ((GA.degree i : ℤ) - 1) from fun j =>
            GA.differentialsModule.differential_mem i j)
      rwa [hi] at h'
    · refine (map_neg GB.classZero _).trans (neg_eq_zero.2 ?_)
      refine ((classZero_homotopyOf GA GB f (-2) v₁
        (GA.differentialsModule.differential i)).trans
          (congrArg _ (mapRange_classZero_partialD GA (A.obj.d (GA.gen i))))).trans ?_
      exact (evalValues_congr GA f fun j _ => hcl j).trans (h₂ i hi)
  choose w hw hdw using hstep
  let v : GA.Index → (valueModule f).carrier := fun i =>
    if hi : GA.degree i = 2 then w i hi else v₁ i
  have hv : ∀ i, v i ∈ (valueModule f).deg (GA.degree i + (-2 + 1)) := fun i => by
    by_cases hi : GA.degree i = 2
    · simp only [v, dif_pos hi, hi]
      exact hw i hi
    · simp only [v, dif_neg hi]
      exact hv₁ i
  have hbelow : GA.IsHomotopyBelow
      (0 : homCycles GA.differentialsModule.toDGModule (valueModule f) (-2)) 3 v := by
    refine ⟨hv, fun i hi => ?_⟩
    have hlow : GA.homotopyOf (-2) v (GA.differentialsModule.differential i) =
        GA.homotopyOf (-2) v₁ (GA.differentialsModule.differential i) :=
      extendDeg_congr _ _ fun j hj => dif_neg (by
        have := GA.differentialsModule.rank_lt i j hj
        change GA.degree j < GA.degree i at this
        omega)
    rw [homD_apply, GA.d_basisElt, hlow, GA.homotopyOf_gen,
      show ((-2 + 1 : ℤ).negOnePow : ℤ) = -1 by norm_num, neg_one_smul, sub_neg_eq_add]
    show _ = (0 : (valueModule f).carrier)
    rcases Nat.lt_succ_iff.1 hi |>.eq_or_lt with hi2 | hi1
    · rw [show v i = w i hi2 from dif_pos hi2, hdw i hi2, neg_add_cancel]
    · have hz : GA.homotopyOf (-2) v₁ (GA.differentialsModule.differential i) = 0 :=
        GA.homotopyOf_eq_zero _ fun j hj => if_neg (by
          have := GA.differentialsModule.rank_lt i j hj
          change GA.degree j < GA.degree i at this
          omega)
      rw [hz, add_zero]
      exact GB.eq_zero_of_neg (by omega : (GA.degree i : ℤ) + (-2 + 1) - 1 < 0)
        (B.obj.d_mem (hv i))
  obtain ⟨s, hs, hsd, hsv⟩ := GA.exists_homotopy_extending _ hexact hcontract (by omega) hbelow
  refine ⟨⟨s.comp GA.ofDifferentials.toLinearMap.toAddMonoidHom,
    comp_mem_homCycles (zero_add _) ⟨by simpa using hs, by simpa using hsd⟩
      (ofDifferentials_mem_homCycles GA)⟩, funext fun i => ?_⟩
  show GB.classZero (s (GA.ofDifferentials.toLinearMap.toAddMonoidHom
    (universalDerivation A (GA.gen i))) :) = φ i
  rw [ofDifferentials_universalDerivation_gen]
  by_cases hi : GA.degree i = 1
  · rw [hsv i (by omega)]
    simp only [v, dif_neg (show GA.degree i ≠ 2 by omega)]
    exact hcl i
  · rw [h₁ i hi]
    exact GB.classZero_of_ne (show (GA.degree i : ℤ) + (-2 + 1) ≠ 0 by omega)
      (hs.1 (GA.differentialsModule.gen i).mem)

end DerivedGeometry
