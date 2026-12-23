import Canon.DerivedGeometry.DG.HomBaseChange
import Canon.DerivedGeometry.DG.Kernel
import Canon.Lemmas.DerivedGeometry.DGHom.Lifting
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Amplitude.Existence
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Differentials.LinearBaseChange

/-!
# Null homotopies out of differentials of amplitude `[0, 1]`

Let the linear complex be exact above degree one, with contractions of its boundaries.  For a
cycle of maps of any degree out of the differentials, values of a homotopy on the generators of
degree below `N ≥ 2` extend to a homotopy without changing those of degree below `N - 1`: the
obstruction in a degree `n ≥ 2` is removed by changing the values in degree `n - 1` by cycles.
In particular a map of degree zero to a module without homology in degrees zero and one is null
homotopic.

* `DerivedGeometry.FreeGenerators.exists_homotopy_extending`: the extension;
* `DerivedGeometry.FreeGenerators.mem_homBoundaries_of_vanishing_zero_one`: the consequence.
-/

universe u

open CategoryTheory DirectSum

namespace DerivedGeometry.FreeGenerators

open DGModule SemifreeModule

attribute [local instance] FreeGenerators.order

variable {k : Type u} [CommRing k] [Algebra ℚ k] {A : CommDGAlgCat.{u} k} (G : FreeGenerators A)
  {C : DGModule A.obj} {q : ℤ}

/-- The map of degree `q + 1` with given values on the generators. -/
noncomputable abbrev homotopyOf (q : ℤ) (v : G.Index → C.carrier) :
    G.differentialsModule.toDGModule.carrier →+ C.carrier :=
  G.differentialsModule.extendDeg (q + 1) v

/-- The defect of a homotopy with given values. -/
noncomputable def homotopyDefect (f : homCycles G.differentialsModule.toDGModule C q)
    (v : G.Index → C.carrier) (hv : ∀ i, v i ∈ C.deg (G.degree i + (q + 1))) :
    homCycles G.differentialsModule.toDGModule C q :=
  ⟨f.1 - homD G.differentialsModule.toDGModule C (q + 1) (G.homotopyOf q v),
    sub_mem f.2 (homBoundaries_le_homCycles q
      ⟨_, extendDeg_mem (F := G.differentialsModule) (q + 1) hv, rfl⟩)⟩

/-- The value on a generator. -/
noncomputable abbrev basisElt (i : G.Index) : G.differentialsModule.toDGModule.carrier :=
  (G.differentialsModule.gen i).val

theorem homotopyOf_gen (v : G.Index → C.carrier) (i : G.Index) :
    G.homotopyOf q v (G.basisElt i) = v i :=
  extendDeg_gen (F := G.differentialsModule) (q + 1) v i

theorem d_basisElt (i : G.Index) :
    G.differentialsModule.toDGModule.d (G.basisElt i) = G.differentialsModule.differential i :=
  G.differentialsModule.d_gen i

theorem homotopyOf_congr {v v' : G.Index → C.carrier} {i : G.Index}
    (h : ∀ j, G.degree j ≤ G.degree i → v j = v' j) :
    homD G.differentialsModule.toDGModule C (q + 1) (G.homotopyOf q v) (G.basisElt i) =
      homD G.differentialsModule.toDGModule C (q + 1) (G.homotopyOf q v') (G.basisElt i) := by
  rw [homD_apply, homD_apply, d_basisElt]
  refine congrArg₂ (fun a b => C.d a - ((q + 1).negOnePow : ℤ) • b) ?_
    (extendDeg_congr (q + 1) _ fun j hj => h j (G.differentialsModule.rank_lt i j hj).le)
  rw [homotopyOf_gen, homotopyOf_gen, h i le_rfl]

theorem homotopyOf_eq_zero {v : G.Index → C.carrier} (x : G.Index →₀ A.obj.carrier)
    (h : ∀ j, x j ≠ 0 → v j = 0) : G.homotopyOf q v x = 0 := by
  rw [← x.sum_single]
  refine (map_sum (G.homotopyOf q v) _ _).trans (Finset.sum_eq_zero fun j hj => ?_)
  refine (extendDeg_single (F := G.differentialsModule) (q + 1) v j (x j)).trans ?_
  rw [h j (Finsupp.mem_support_iff.1 hj), smul_zero]

theorem homotopyOf_add (v v' : G.Index → C.carrier) :
    G.homotopyOf q (v + v') = G.homotopyOf q v + G.homotopyOf q v' := by
  refine Finsupp.addHom_ext (M := A.obj.carrier) fun i c => ?_
  exact (extendDeg_single (q + 1) _ i c).trans ((smul_add _ _ _).trans
    (congrArg₂ (· + ·) (extendDeg_single (q + 1) v i c).symm
      (extendDeg_single (q + 1) v' i c).symm))

theorem homotopyOf_zsmul (m : ℤ) (v : G.Index → C.carrier) (x : G.Index →₀ A.obj.carrier) :
    G.homotopyOf q (m • v) x = m • G.homotopyOf q v x := by
  induction x using Finsupp.induction_linear with
  | zero => exact (map_zero _).trans ((congrArg (m • ·) (map_zero _)).trans (smul_zero m)).symm
  | add a b ha hb =>
    exact (map_add _ a b).trans ((congrArg₂ (· + ·) ha hb).trans
      ((smul_add m _ _).symm.trans (congrArg (m • ·) (map_add _ a b)).symm))
  | single i c =>
    refine (extendDeg_single (F := G.differentialsModule) (q + 1) (m • v) i c).trans ?_
    refine ((smul_comm _ m (v i)).trans ?_)
    exact congrArg (m • ·) (extendDeg_single (F := G.differentialsModule) (q + 1) v i c).symm

/-- A cycle of maps sends a combination of generators into the combination of their values. -/
theorem apply_eq_sum (t : homCycles G.differentialsModule.toDGModule C q)
    (x : G.Index →₀ A.obj.carrier) :
    t.1 x = x.sum fun i c => Twist.twistPow A.obj q c • t.1 (G.basisElt i) := by
  conv_lhs => rw [← x.sum_single]
  refine (map_sum t.1 _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
  refine (congrArg t.1 (?_ : _ = x i • G.basisElt i)).trans (map_smul_twist t.2.1 _ _)
  show Finsupp.single i (x i) = x i • Finsupp.single i (1 : A.obj.carrier)
  rw [Finsupp.smul_single, smul_eq_mul, mul_one]

omit [Algebra ℚ k] in
/-- A cycle of maps commutes with the differentials up to the sign. -/
theorem d_apply_eq {M : DGModule A.obj} (t : homCycles M C q) (x : M.carrier) :
    C.d (t.1 x) = (q.negOnePow : ℤ) • t.1 (M.d x) :=
  sub_eq_zero.1 (DFunLike.congr_fun (show homD M C q t.1 = 0 from t.2.2) x)

/-- If a defect kills the generators of degree below `n`, its values in degree `n` are cycles. -/
theorem defect_cycle {n : ℕ} (t : homCycles G.differentialsModule.toDGModule C q)
    (ht : ∀ i, G.degree i < n → t.1 (G.basisElt i) = 0) {i : G.Index} (hi : G.degree i = n) :
    t.1 (G.basisElt i) ∈ C.cycles ((n : ℤ) + q) := by
  subst hi
  refine ⟨t.2.1.1 (G.differentialsModule.gen i).mem, ?_⟩
  show C.d (t.1 (G.basisElt i)) = 0
  rw [d_apply_eq t]
  refine (congrArg (_ • ·) ?_).trans (smul_zero _)
  refine (congrArg t.1 (G.differentialsModule.d_gen i)).trans ((G.apply_eq_sum t _).trans ?_)
  refine Finset.sum_eq_zero fun j hj => ?_
  show _ • t.1 (G.basisElt j) = 0
  rw [ht j (G.differentialsModule.rank_lt i j (Finsupp.mem_support_iff.1 hj)), smul_zero]

omit [Algebra ℚ k] in
/-- A boundary of degree zero times a cycle is a boundary. -/
theorem smul_mem_boundaries {n : ℤ} {a : A.obj.carrier} (ha : a ∈ A.obj.deg 0)
    (hcl : G.classZero a = 0) {z : C.carrier} (hz : z ∈ C.cycles n) :
    a • z ∈ C.boundaries n := by
  obtain ⟨b, hb, rfl⟩ := (G.classZero_eq_zero_iff ha).1 hcl
  refine ⟨b • z, by simpa [add_comm] using C.smul_mem hb hz.1, ?_⟩
  rw [C.d_smul z hb, show C.d z = 0 from hz.2, smul_zero, smul_zero, add_zero]

omit [Algebra ℚ k] in
include G in
/-- A scalar of degree zero times a boundary is a boundary. -/
theorem deg_zero_smul_mem_boundaries {n : ℤ} {a : A.obj.carrier} (ha : a ∈ A.obj.deg 0)
    {z : C.carrier} (hz : z ∈ C.boundaries n) : a • z ∈ C.boundaries n := by
  obtain ⟨w, hw, rfl⟩ := hz
  refine ⟨a • w, by simpa using C.smul_mem ha hw, ?_⟩
  have hd : A.obj.d a = 0 := G.eq_zero_of_neg (by omega : (0 : ℤ) - 1 < 0) (A.obj.d_mem ha)
  rw [C.d_smul w ha, hd, zero_smul, zero_add, Int.negOnePow_zero, Units.val_one, one_smul]

/-- A defect that kills the generators below degree `n` is a boundary on a combination in degree
`n` whose classes are a linear boundary. -/
theorem sum_smul_mem_boundaries {n : ℕ} (t : homCycles G.differentialsModule.toDGModule C q)
    (ht : ∀ i, G.degree i < n → t.1 (G.basisElt i) = 0) {x : G.Index →₀ A.obj.carrier}
    (hx : ∀ i, x i ∈ A.obj.deg 0) (hxs : ∀ i, G.degree i ≠ n → x i = 0) {η : G.LinearModule}
    (hη : η ∈ G.linearPiece (n + 1)) (hcl : ∀ i, G.classZero (x i) = G.linearD η i) :
    t.1 x ∈ C.boundaries ((n : ℤ) + q) := by
  choose b hb hbη using fun i => G.exists_classZero_eq (η i)
  let δ : G.Index → (G.Index →₀ A.obj.carrier) := fun i => G.partialD (A.obj.d (G.gen i))
  let z : G.Index →₀ A.obj.carrier := ∑ i ∈ η.support, b i • δ i
  have hdeg : ∀ i ∈ η.support, G.degree i = n + 1 := fun i hi =>
    by_contra fun h => Finsupp.mem_support_iff.1 hi ((G.mem_linearPiece).1 hη i h)
  have hzdeg : ∀ j, z j ∈ A.obj.deg ((n : ℤ) - G.degree j) := fun j => by
    rw [Finsupp.finsetSum_apply]
    refine sum_mem fun i hi => ?_
    have h := SetLike.mul_mem_graded (hb i) (G.partialD_mem (A.obj.d_mem (G.gen_mem i)) j)
    rw [hdeg i hi] at h
    simpa [δ, Nat.cast_succ] using h
  have hz : t.1 z ∈ C.boundaries ((n : ℤ) + q) := by
    refine (congrArg t.1 (rfl : z = _)).trans (map_sum t.1 _ _) ▸ sum_mem fun i hi => ?_
    refine (map_smul_twist t.2.1 (b i) (δ i)).symm ▸
      G.deg_zero_smul_mem_boundaries (Twist.twistPow_mem q (hb i)) ?_
    refine ⟨(q.negOnePow : ℤ) • t.1 (G.basisElt i), zsmul_mem ?_ _, ?_⟩
    · have h := t.2.1.1 (G.differentialsModule.gen i).mem
      rw [show (G.differentialsModule.gen i).degree = (G.degree i : ℤ) from rfl, hdeg i hi] at h
      rwa [show (n : ℤ) + q + 1 = ((n + 1 : ℕ) : ℤ) + q by omega]
    · rw [map_zsmul, d_apply_eq t, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
        one_smul]
      exact congrArg t.1 (G.differentialsModule.d_gen i)
  have hdiff : t.1 (x - z : G.Index →₀ A.obj.carrier) ∈ C.boundaries ((n : ℤ) + q) := by
    rw [G.apply_eq_sum t]
    refine sum_mem fun j _ => ?_
    show Twist.twistPow A.obj q ((x - z : G.Index →₀ A.obj.carrier) j) • t.1 (G.basisElt j) ∈
      C.boundaries ((n : ℤ) + q)
    rcases lt_trichotomy (G.degree j) n with hj | hj | hj
    · rw [ht j hj, smul_zero]
      exact zero_mem _
    · refine G.smul_mem_boundaries (Twist.twistPow_mem q ?_) ?_ (G.defect_cycle t ht hj)
      · have h := hzdeg j
        rw [hj, sub_self] at h
        exact sub_mem (hx j) h
      · rw [classZero_twistPow, Finsupp.sub_apply, map_sub, hcl, sub_eq_zero,
          Finsupp.finsetSum_apply, map_sum, linearD, Finsupp.linearCombination_apply, Finsupp.sum,
          Finsupp.finsetSum_apply]
        exact Finset.sum_congr rfl fun i _ => by
          rw [Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, hbη,
            classZero_partialD]
    · rw [Finsupp.sub_apply, hxs j (by omega), G.eq_zero_of_neg (by omega) (hzdeg j), sub_zero,
        map_zero, zero_smul]
      exact zero_mem _
  let t' : (G.Index →₀ A.obj.carrier) →+ C.carrier := t.1
  have h : t' (x - z) + t' z ∈ C.boundaries ((n : ℤ) + q) := add_mem hdiff hz
  rwa [← map_add, sub_add_cancel] at h

omit [Algebra ℚ k] in
/-- A map on a piece is the combination of its values on the generators. -/
theorem coe_apply_eq_sum {a b : ℕ} (h : G.linearPiece a →ₗ[A.zeroHomology] G.linearPiece b)
    (z : G.linearPiece a) {p : G.Index → G.LinearModule}
    (hp : ∀ j (hj : G.degree j = a), p j = (h ⟨Finsupp.single j 1, (G.mem_linearPiece).2 fun l hl =>
      Finsupp.single_eq_of_ne (by rintro rfl; exact hl hj)⟩).1) :
    (h z).1 = z.1.sum fun j c => c • p j := by
  classical
  have hdeg : ∀ j ∈ z.1.support, G.degree j = a := fun j hj =>
    by_contra fun hne => Finsupp.mem_support_iff.1 hj ((G.mem_linearPiece).1 z.2 j hne)
  have hz : z = ∑ j ∈ z.1.support.attach, z.1 j.1 •
      (⟨Finsupp.single j.1 1, (G.mem_linearPiece).2 fun l hl => Finsupp.single_eq_of_ne (by
          rintro rfl
          exact hl (hdeg _ j.2))⟩ : G.linearPiece a) := Subtype.ext (by
    rw [AddSubmonoidClass.coe_finsetSum]
    conv_lhs => rw [← z.1.sum_single, Finsupp.sum,
      ← Finset.sum_attach z.1.support fun j => Finsupp.single j (z.1 j)]
    exact Finset.sum_congr rfl fun j _ => (Finsupp.smul_single_one _ _).symm)
  conv_lhs => rw [hz, map_sum, AddSubmonoidClass.coe_finsetSum]
  simp only [Finsupp.sum, map_smul, Submodule.coe_smul]
  rw [← Finset.sum_attach z.1.support fun j => z.1 j • p j]
  exact Finset.sum_congr rfl fun j _ => by rw [hp j.1 (hdeg _ j.2)]

variable (f : homCycles G.differentialsModule.toDGModule C q)

/-- The values are a homotopy on the generators of degree below `n`. -/
def IsHomotopyBelow (n : ℕ) (v : G.Index → C.carrier) : Prop :=
  (∀ i, v i ∈ C.deg (G.degree i + (q + 1))) ∧ ∀ i, G.degree i < n →
    homD G.differentialsModule.toDGModule C (q + 1) (G.homotopyOf q v) (G.basisElt i) =
      f.1 (G.basisElt i)

theorem exists_isHomotopyBelow_succ (hexact : Amplitude.IsExactAfterTensor G)
    (hcontract : ∀ d, ∃ h : G.linearPiece (d + 1) →ₗ[A.zeroHomology] G.linearPiece (d + 2),
      ∀ z, G.linearDiff (d + 1) (h (G.linearDiff (d + 1) z)) = G.linearDiff (d + 1) z)
    (n : ℕ) (hC : n ≤ 1 → C.HomologyVanishes ((n : ℤ) + q)) (v : G.Index → C.carrier)
    (hv : G.IsHomotopyBelow f n v) :
    ∃ v', G.IsHomotopyBelow f (n + 1) v' ∧ ∀ i, G.degree i + 1 < n → v' i = v i := by
  classical
  let t := G.homotopyDefect f v hv.1
  have ht : ∀ i, G.degree i < n → t.1 (G.basisElt i) = 0 := fun i hi => by
    show f.1 _ - _ = 0
    rw [hv.2 i hi, sub_self]
  suffices ∃ u : G.Index → C.carrier, (∀ i, u i ∈ C.deg (G.degree i + (q + 1))) ∧
      (∀ i, G.degree i + 1 < n → u i = 0) ∧ ∀ i, G.degree i ≤ n →
        homD G.differentialsModule.toDGModule C (q + 1) (G.homotopyOf q u) (G.basisElt i) =
          t.1 (G.basisElt i) by
    obtain ⟨u, hu, hu₀, hd⟩ := this
    refine ⟨v + u, ⟨fun i => add_mem (hv.1 i) (hu i), fun i hi => ?_⟩,
      fun i hi => (congrArg (v i + ·) (hu₀ i hi)).trans (add_zero _)⟩
    rw [homotopyOf_add, map_add, AddMonoidHom.add_apply, hd i (by omega)]
    exact add_sub_cancel _ _
  -- the primitives of the values in degree `n`, after a correction in degree `n - 1`
  suffices ∃ c : G.Index → C.carrier, (∀ i, c i ∈ C.cycles (G.degree i + (q + 1))) ∧
      (∀ i, G.degree i + 1 ≠ n → c i = 0) ∧ ∀ i, G.degree i = n →
        t.1 (G.basisElt i) + ((q + 1).negOnePow : ℤ) •
          G.homotopyOf q c (G.differentialsModule.differential i) ∈
            C.boundaries ((n : ℤ) + q) by
    obtain ⟨c, hc, hc₀, hw⟩ := this
    choose w hw hdw using hw
    let u : G.Index → C.carrier := fun i => if h : G.degree i = n then w i h else c i
    have hu : ∀ i, u i ∈ C.deg (G.degree i + (q + 1)) := fun i => by
      by_cases h : G.degree i = n
      · simpa [u, h, add_assoc] using hw i h
      · simpa [u, h] using (hc i).1
    have hlow : ∀ i, G.degree i ≠ n → u i = c i := fun i h => dif_neg h
    refine ⟨u, hu, fun i hi => (hlow i (by omega)).trans (hc₀ i (by omega)), fun i hi => ?_⟩
    have hS : G.homotopyOf q u (G.differentialsModule.differential i) =
        G.homotopyOf q c (G.differentialsModule.differential i) :=
      extendDeg_congr (q + 1) _ fun j hj => hlow j (by
        have := G.differentialsModule.rank_lt i j hj
        change G.degree j < G.degree i at this
        omega)
    rw [homD_apply, d_basisElt, hS, homotopyOf_gen]
    rcases hi.lt_or_eq with hlt | heq
    · have hz : G.homotopyOf q c (G.differentialsModule.differential i) = 0 :=
        G.homotopyOf_eq_zero _ fun j hj => hc₀ j (by
          have := G.differentialsModule.rank_lt i j hj
          change G.degree j < G.degree i at this
          omega)
      rw [hz, smul_zero, sub_zero, hlow i (by omega), show C.d (c i) = 0 from (hc i).2, ht i hlt]
    · rw [show u i = w i heq from dif_pos heq, hdw i heq, add_sub_cancel_right]
  obtain hn | ⟨d, rfl⟩ : n ≤ 1 ∨ ∃ d, n = d + 2 :=
    (le_or_gt n 1).imp_right fun h => ⟨n - 2, by omega⟩
  · refine ⟨0, fun i => zero_mem _, fun i _ => rfl, fun i hi => ?_⟩
    have hz : G.homotopyOf q (0 : G.Index → C.carrier) (G.differentialsModule.differential i) = 0 :=
      G.homotopyOf_eq_zero _ fun j _ => rfl
    rw [hz, smul_zero, add_zero]
    exact hC hn (G.defect_cycle t ht hi)
  obtain ⟨h, hh⟩ := hcontract d
  let p : G.Index → G.LinearModule := fun j =>
    if hj : G.degree j = d + 1 then
      (h ⟨Finsupp.single j 1, (G.mem_linearPiece).2 fun l hl =>
        Finsupp.single_eq_of_ne (by rintro rfl; exact hl hj)⟩).1
    else 0
  have hp : ∀ j, p j ∈ G.linearPiece (d + 2) := fun j => by
    by_cases hj : G.degree j = d + 1
    · simp only [p, dif_pos hj, Submodule.coe_mem]
    · simp only [p, dif_neg hj, zero_mem]
  choose b hb hbp using fun j i => G.exists_classZero_eq (p j i)
  -- lifts of the values of the contraction
  let lift : G.Index → (G.Index →₀ A.obj.carrier) := fun j =>
    Finsupp.onFinset (p j).support (fun i => if i ∈ (p j).support then b j i else 0)
      fun i hi => by by_contra hne; exact hi (if_neg hne)
  have hmem : ∀ j i, lift j i ∈ A.obj.deg 0 := fun j i => by
    show (if i ∈ (p j).support then b j i else 0) ∈ A.obj.deg 0
    split_ifs
    exacts [hb j i, zero_mem _]
  have hsupp : ∀ j i, lift j i ≠ 0 → G.degree i = d + 2 ∧ G.degree j = d + 1 := fun j i hi => by
    have hi' : i ∈ (p j).support := by_contra fun h => hi (if_neg h)
    refine ⟨by_contra fun h => Finsupp.mem_support_iff.1 hi' ((G.mem_linearPiece).1 (hp j) i h),
      by_contra fun h => ?_⟩
    simp [p, dif_neg h] at hi'
  have hliftcl : ∀ j i, G.classZero (lift j i) = p j i := fun j i => by
    show G.classZero (if i ∈ (p j).support then b j i else 0) = _
    split_ifs with hi
    · exact hbp j i
    · rw [map_zero, Finsupp.notMem_support_iff.1 hi]
  -- the sign that turns the differential of the correction into a difference
  let s : ℤ := -((q + 1).negOnePow : ℤ)
  have hlift : ∀ {m : ℤ} (j : G.Index), (∀ i, lift j i ∈ A.obj.deg (m - G.degree i)) →
      t.1 (lift j) ∈ C.deg (m + q) := fun j h => t.2.1.1 h
  refine ⟨s • fun j => t.1 (lift j), fun j => zsmul_mem (AddSubgroup.mem_inf.2 ⟨?_, ?_⟩) _,
    fun j hj => ?_, fun i hi => ?_⟩
  · rw [← add_assoc, add_right_comm]
    refine hlift j fun i => ?_
    show lift j i ∈ A.obj.deg ((G.degree j : ℤ) + 1 - G.degree i)
    by_cases h0 : lift j i = 0
    · rw [h0]; exact zero_mem _
    · obtain ⟨h1, h2⟩ := hsupp j i h0
      rw [h1, h2, show ((d + 1 : ℕ) : ℤ) + 1 - ((d + 2 : ℕ) : ℤ) = 0 by omega]
      exact hmem j i
  · show C.d (t.1 (lift j)) = 0
    rw [G.apply_eq_sum t, Finsupp.sum, map_sum]
    refine Finset.sum_eq_zero fun i hi => ?_
    obtain ⟨h1, -⟩ := hsupp j i (Finsupp.mem_support_iff.1 hi)
    have hm := Twist.twistPow_mem q (hmem j i)
    rw [C.d_smul _ hm, show C.d (t.1 (G.basisElt i)) = 0 from (G.defect_cycle t ht h1).2,
      smul_zero, smul_zero, add_zero,
      G.eq_zero_of_neg (by omega : (0 : ℤ) - 1 < 0) (A.obj.d_mem hm), zero_smul]
  · have : lift j = 0 := Finsupp.ext fun i => by_contra fun h => hj (by
      obtain ⟨-, h2⟩ := hsupp j i h; omega)
    show s • t.1 (lift j) = 0
    rw [show t.1 (lift j) = 0 from (congrArg t.1 this).trans (map_zero t.1), smul_zero]
  -- the corrected value is a boundary
  let δ : G.Index →₀ A.obj.carrier := G.differentialsModule.differential i
  let y : G.Index →₀ A.obj.carrier := δ.sum fun j a => Twist.twistPow A.obj 1 a • lift j
  have hy : G.homotopyOf q (fun j => t.1 (lift j)) δ = t.1 y := by
    rw [← δ.sum_single]
    refine (map_sum (G.homotopyOf q fun j => t.1 (lift j)) _ _).trans ?_
    refine (Finset.sum_congr rfl fun j _ => ?_).trans (map_sum t.1 _ _).symm
    refine (extendDeg_single (F := G.differentialsModule) (q + 1)
      (fun j => t.1 (lift j)) j (δ j)).trans ?_
    rw [← Twist.twistPow_twistPow]
    exact (map_smul_twist t.2.1 _ _).symm
  have hdeg : ∀ j l, Twist.twistPow A.obj 1 (δ j) * lift j l ∈ A.obj.deg 0 ∧
      (G.degree l ≠ d + 2 → Twist.twistPow A.obj 1 (δ j) * lift j l = 0) := fun j l => by
    by_cases h0 : lift j l = 0
    · rw [h0, mul_zero]; exact ⟨zero_mem _, fun _ => rfl⟩
    · obtain ⟨h1, h2⟩ := hsupp j l h0
      have hm : δ j ∈ A.obj.deg 0 := by
        have := G.partialD_mem (A.obj.d_mem (G.gen_mem i)) j
        rwa [hi, h2, show ((d + 2 : ℕ) : ℤ) - 1 - ((d + 1 : ℕ) : ℤ) = 0 by omega] at this
      exact ⟨by simpa using SetLike.mul_mem_graded (Twist.twistPow_mem 1 hm) (hmem j l),
        fun h => absurd h1 h⟩
  let t' : (G.Index →₀ A.obj.carrier) →+ C.carrier := t.1
  have hyl : ∀ l, y l = ∑ j ∈ δ.support, Twist.twistPow A.obj 1 (δ j) * lift j l := fun l => by
    show (∑ j ∈ δ.support, Twist.twistPow A.obj 1 (δ j) • lift j) l = _
    rw [Finsupp.finsetSum_apply]
    rfl
  rw [G.homotopyOf_zsmul s (fun j => t.1 (lift j)) δ, hy, smul_smul, mul_neg, ← Units.val_mul,
    Int.units_mul_self, Units.val_one, neg_one_zsmul, ← sub_eq_add_neg,
    show t.1 (G.basisElt i) - t.1 y = t' (Finsupp.single i 1 - y) from (map_sub t' _ _).symm]
  let e : G.linearPiece (d + 2) := ⟨Finsupp.single i 1, (G.mem_linearPiece).2 fun l hl =>
    Finsupp.single_eq_of_ne (by rintro rfl; exact hl hi)⟩
  obtain ⟨η, hη⟩ := Amplitude.exists_primitive_of_exact G hexact d
    (e - h (G.linearDiff (d + 1) e)) (by rw [map_sub, hh, sub_self])
  refine G.sum_smul_mem_boundaries t ht (η := η.1) (fun l => ?_) (fun l hl => ?_) η.2 fun l => ?_
  · refine sub_mem ?_ (hyl l ▸ sum_mem fun j _ => (hdeg j l).1)
    show Finsupp.single i (1 : A.obj.carrier) l ∈ _
    rw [Finsupp.single_apply]
    split_ifs
    exacts [SetLike.one_mem_graded _, zero_mem _]
  · show Finsupp.single i (1 : A.obj.carrier) l - y l = 0
    rw [Finsupp.single_eq_of_ne (by rintro rfl; exact hl hi), hyl, zero_sub, neg_eq_zero]
    exact Finset.sum_eq_zero fun j _ => (hdeg j l).2 hl
  · have key : (h (G.linearDiff (d + 1) e)).1 l =
        G.classZero (y l) := by
      have hD : (G.linearDiff (d + 1) e).1 = G.linearPart (A.obj.d (G.gen i)) := by
        rw [coe_linearDiff, linearD_single, one_smul]
      have hsum : ∀ z : G.linearPiece (d + 1), (h z).1 = z.1.sum fun j a => a • p j := fun z =>
        G.coe_apply_eq_sum h z fun j hj => dif_pos hj
      rw [hsum, hD,
        hyl, map_sum, Finsupp.sum, Finsupp.finsetSum_apply]
      refine (Finset.sum_subset (fun j hj => ?_) fun j _ hj => ?_).trans
        (Finset.sum_congr rfl fun j _ => ?_)
      · refine Finsupp.mem_support_iff.2 fun h0 => Finsupp.mem_support_iff.1 hj ?_
        rw [← classZero_partialD]
        exact (congrArg G.classZero h0).trans (map_zero _)
      · rw [Finsupp.notMem_support_iff.1 hj, zero_smul, Finsupp.zero_apply]
      · rw [Finsupp.smul_apply, smul_eq_mul, map_mul,
          classZero_twistPow, hliftcl, ← classZero_partialD]
        rfl
    rw [← coe_linearDiff, hη]
    show G.classZero (Finsupp.single i (1 : A.obj.carrier) l - y l) =
      Finsupp.single i (1 : A.zeroHomology) l - (h (G.linearDiff (d + 1) e)).1 l
    rw [map_sub]
    refine congrArg₂ (· - ·) ?_ key.symm
    by_cases hl : l = i
    · subst hl
      rw [Finsupp.single_eq_same, Finsupp.single_eq_same, map_one]
    · rw [Finsupp.single_eq_of_ne hl, Finsupp.single_eq_of_ne hl, map_zero]

/-- **Extension of homotopies.** With an exact linear complex above degree one and contractions
of its boundaries, values of a homotopy on the generators of degree below `N ≥ 2` extend to a
homotopy, keeping the values in degrees below `N - 1`. -/
theorem exists_homotopy_extending (hexact : Amplitude.IsExactAfterTensor G)
    (hcontract : ∀ d, ∃ h : G.linearPiece (d + 1) →ₗ[A.zeroHomology] G.linearPiece (d + 2),
      ∀ z, G.linearDiff (d + 1) (h (G.linearDiff (d + 1) z)) = G.linearDiff (d + 1) z)
    {N : ℕ} (hN : 2 ≤ N) {v₀ : G.Index → C.carrier} (h : G.IsHomotopyBelow f N v₀) :
    ∃ s ∈ gradedHom G.differentialsModule.toDGModule C (q + 1),
      homD G.differentialsModule.toDGModule C (q + 1) s = f.1 ∧
        ∀ i, G.degree i + 1 < N → s (G.basisElt i) = v₀ i := by
  choose next hnext hkeep using fun (m : ℕ) (v : {v // G.IsHomotopyBelow f (N + m) v}) =>
    G.exists_isHomotopyBelow_succ f hexact hcontract (N + m) (fun hm => absurd hm (by omega))
      v.1 v.2
  let seq : ∀ m, {v // G.IsHomotopyBelow f (N + m) v} := fun m =>
    Nat.rec (motive := fun m => {v // G.IsHomotopyBelow f (N + m) v}) ⟨v₀, h⟩
      (fun m v => ⟨next m v, hnext m v⟩) m
  have hstable : ∀ i m₀ m, G.degree i + 1 < N + m₀ → m₀ ≤ m →
      (seq m).1 i = (seq m₀).1 i := by
    intro i m₀ m h₀ hm
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih => exact (hkeep m (seq m) i (by omega)).trans ih
  let v : G.Index → C.carrier := fun i => (seq (G.degree i)).1 i
  have hs := extendDeg_mem (F := G.differentialsModule) (q + 1) (v := v) fun i => (seq _).2.1 i
  refine ⟨G.homotopyOf q v, hs, AddMonoidHom.ext fun x =>
    apply_congr (by simpa using homD_mem _ _ hs) f.2.1 _ fun i _ => ?_, fun i hi => ?_⟩
  · refine (G.homotopyOf_congr fun j hj => ?_).trans ((seq (G.degree i)).2.2 i (by omega))
    exact (hstable j (G.degree j) (G.degree i) (by omega) hj).symm
  · rw [homotopyOf_gen]
    exact hstable i 0 (G.degree i) (by omega) (Nat.zero_le _)

/-- **Null homotopies.** With an exact linear complex above degree one and contractions of its
boundaries, a map from the differentials to a module without homology in degrees zero and one
is null homotopic. -/
theorem mem_homBoundaries_of_vanishing_zero_one
    (f : homCycles G.differentialsModule.toDGModule C 0) (hexact : Amplitude.IsExactAfterTensor G)
    (hcontract : ∀ d, ∃ h : G.linearPiece (d + 1) →ₗ[A.zeroHomology] G.linearPiece (d + 2),
      ∀ z, G.linearDiff (d + 1) (h (G.linearDiff (d + 1) z)) = G.linearDiff (d + 1) z)
    (h₀ : C.HomologyVanishes 0) (h₁ : C.HomologyVanishes 1) :
    f.1 ∈ homBoundaries G.differentialsModule.toDGModule C 0 := by
  obtain ⟨v₁, hv₁, -⟩ := G.exists_isHomotopyBelow_succ f hexact hcontract 0 (fun _ => h₀) 0
    ⟨fun _ => zero_mem _, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  obtain ⟨v₂, hv₂, -⟩ := G.exists_isHomotopyBelow_succ f hexact hcontract 1 (fun _ => h₁) v₁ hv₁
  obtain ⟨s, hs, hsd, -⟩ := G.exists_homotopy_extending f hexact hcontract le_rfl hv₂
  exact ⟨s, hs, hsd⟩

end DerivedGeometry.FreeGenerators
