import Canon.Lemmas.BandInsulator.ClassGroups
import Canon.Lemmas.BandInsulator.PlaneValues
import Canon.Lemmas.KTheory.ChiralChain
import Canon.Lemmas.FurtherNotions.FredholmK.Isomorphism
import Canon.Lemmas.FurtherNotions.FredholmK.PointIndex
import Canon.Lemmas.FurtherNotions.FredholmK.Stable
import Canon.Lemmas.FurtherNotions.TwistedFredholm.KleinTwist
import Canon.Lemmas.FurtherNotions.TwistedFredholm.LineTriple
import Canon.FurtherNotions.TwistedFredholm

/-!
# Tests for twisted K-theory by Fredholm operators

* Bundles: antiunitary symmetries and Kramers' theorem, even and odd vectors, momenta, a real line.
* Families: they are Fredholm operators; a particle-hole symmetry makes a pairing antisymmetric.
* The group: the index over a point, representations of a finite group, edge modes of chains,
  invertible families, and the isomorphisms with Karoubi's group and with Real and complex K-theory
  of tori.
* The difference of the two gradations of a family.
* Sums and negatives of classes, and when two families have one class.
-/

noncomputable section

open AltlandZirnbauer KTheory
open scoped InnerProductSpace

namespace FurtherNotions.TwistedFredholmSanity

/-! ### Twisted Hilbert bundles -/

/-- Elements with `φ = -1` act antilinearly. -/
theorem op_smul_of_antilinear : ∀ {τ : EquivariantTwist} (H : TwistedHilbertBundle τ)
    (e : τ.extension.carrier), τ.antilinearSign (τ.extension.ext.rightHom e) = -1 →
    ∀ x (z : ℂ) v, H.op e x (z • v) = starRingEnd ℂ z • H.op e x v := by
  intro τ H e he x z v
  rw [H.op_smul]
  simp [EquivariantTwist.antiFlag, he, cjNum]

/-- **Kramers**: an antiunitary symmetry of square `-1` that fixes a point carries every vector over
it to an orthogonal one. -/
theorem kramers : ∀ {τ : EquivariantTwist} (H : TwistedHilbertBundle τ) (e : τ.extension.carrier)
    (x : τ.space), τ.antilinearSign (τ.extension.ext.rightHom e) = -1 →
    e * e = τ.extension.ext.inl (-1) → τ.act (τ.extension.ext.rightHom e) x = x →
    ∀ v, ⟪v, H.op e x v⟫_ℂ = 0 := by
  intro τ H e x he hee hx v
  have h₁ := H.inner_op e x v (H.op e x v)
  have h₂ := H.op_mul e e x v
  rw [hx, hee, H.op_inl] at h₂
  rw [← h₂, he] at h₁
  simp only [signConj, show (-1 : ℤˣ) ≠ 1 by decide, if_false, inner_conj_symm] at h₁
  simp only [Circle.coe_neg, Circle.coe_one, neg_smul, one_smul, inner_neg_right] at h₁
  have h₃ : ⟪H.op e x v, v⟫_ℂ = 0 := by linear_combination -(1 / 2 : ℂ) * h₁
  rw [← inner_conj_symm, h₃, map_zero]

/-- Every vector is the sum of an even and an odd one, which are orthogonal. -/
theorem exists_even_add_odd : ∀ {τ : EquivariantTwist} (H : TwistedHilbertBundle τ) (x : τ.space)
    (v : H.fiber), ∃ v₀ v₁, H.grading x v₀ = v₀ ∧ H.grading x v₁ = -v₁ ∧ v = v₀ + v₁ ∧
      ⟪v₀, v₁⟫_ℂ = 0 := by
  intro τ H x v
  refine ⟨(2⁻¹ : ℂ) • (v + H.grading x v), (2⁻¹ : ℂ) • (v - H.grading x v), ?_, ?_, by module, ?_⟩
  · rw [map_smul, map_add, H.grading_grading, add_comm]
  · rw [map_smul, map_sub, H.grading_grading, ← smul_neg, neg_sub]
  · have h : ⟪H.grading x v, v⟫_ℂ = ⟪v, H.grading x v⟫_ℂ :=
      (H.isSelfAdjoint_grading x).isSymmetric v v
    have h' : ⟪H.grading x v, H.grading x v⟫_ℂ = ⟪v, v⟫_ℂ :=
      ((H.isSelfAdjoint_grading x).isSymmetric v _).trans (by
        show ⟪v, H.grading x (H.grading x v)⟫_ℂ = _
        rw [H.grading_grading])
    simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_sub_right, h, h']
    ring

/-- An odd symmetry that fixes a point exchanges the even and the odd vectors over it: it carries an
even vector to one orthogonal to all even ones. -/
theorem inner_op_of_odd : ∀ {τ : EquivariantTwist} (H : TwistedHilbertBundle τ)
    (e : τ.extension.carrier) (x : τ.space), τ.paritySign (τ.extension.ext.rightHom e) = -1 →
    τ.act (τ.extension.ext.rightHom e) x = x →
    ∀ v w, H.grading x v = v → H.grading x w = w → ⟪w, H.op e x v⟫_ℂ = 0 := by
  intro τ H e x he hx v w hv hw
  have h₁ := H.op_grading e x v
  rw [hv, he, hx] at h₁
  have h₂ : ⟪H.grading x w, H.op e x v⟫_ℂ = ⟪w, H.grading x (H.op e x v)⟫_ℂ :=
    (H.isSelfAdjoint_grading x).isSymmetric w _
  have h₃ : H.grading x (H.op e x v) = -H.op e x v := by
    rw [eq_neg_iff_add_eq_zero, ← sub_eq_zero.2 h₁]
    simp
    abel
  rw [hw, h₃, inner_neg_right] at h₂
  linear_combination (1 / 2 : ℂ) * h₂

/-- Over a momentum at which a translation acts by a phase other than `1` no vector is fixed. -/
theorem eq_zero_of_op_lift : ∀ {τ : EquivariantTwist} (H : TwistedHilbertBundle τ) (n : τ.kernel)
    (x : τ.space) (v : H.fiber), τ.scalar n x ≠ 1 → H.op (τ.lift n) x v = v → v = 0 := by
  intro τ H n x v hn hv
  have h : ((τ.scalar n x : ℂ) - 1) • v = 0 := by rw [sub_smul, one_smul, ← H.op_lift, hv, sub_self]
  exact (smul_eq_zero.1 h).resolve_left fun h => hn (Circle.ext (sub_eq_zero.1 h))

/-! ### Fredholm families -/

section Families

/-- **The kernel has finite dimension.** -/
theorem finiteDimensional_ker : ∀ {τ : EquivariantTwist} {H : TwistedHilbertBundle τ}
    (F : H.OddFredholm) (x : τ.space), FiniteDimensional ℂ (F.toFun x).ker := by
  intro τ H F x
  exact (FloerAnalysis.semiFredholm_of_norm_le _ _ (F.isCompactOperator x)
    (norm_le_of_isCompactOperator_sub _)).1

/-- **The range is closed and is the complement of the kernel**, so the operators are Fredholm. -/
theorem exists_toFun_eq : ∀ {τ : EquivariantTwist} {H : TwistedHilbertBundle τ} (F : H.OddFredholm)
    (x : τ.space) (w : H.fiber), (∀ v, F.toFun x v = 0 → ⟪v, w⟫_ℂ = 0) → ∃ v, F.toFun x v = w := by
  intro τ H F x w hw
  have hc := (FloerAnalysis.semiFredholm_of_norm_le _ _ (F.isCompactOperator x)
    (norm_le_of_isCompactOperator_sub _)).2
  have : CompleteSpace (F.toFun x).range := hc.completeSpace_coe
  have h : w ∈ (F.toFun x).rangeᗮᗮ := fun v hv => hw v <| by
    have h₁ := (Submodule.mem_orthogonal _ _).1 hv _ ⟨F.toFun x v, rfl⟩
    exact inner_self_eq_zero.1 (((F.isSelfAdjoint x).isSymmetric _ _).symm.trans h₁)
  rwa [Submodule.orthogonal_orthogonal] at h

/-- On a bundle without odd vectors a family is zero and the fibres have finite dimension. -/
theorem eq_zero_of_even : ∀ {τ : EquivariantTwist} {H : TwistedHilbertBundle τ} (F : H.OddFredholm)
    (x : τ.space), (∀ v, H.grading x v = v) →
    (∀ v, F.toFun x v = 0) ∧ FiniteDimensional ℂ H.fiber := by
  intro τ H F x h
  have h₀ (v : H.fiber) : F.toFun x v = 0 := by
    have h₁ := F.odd x v
    rw [h, h] at h₁
    linear_combination (norm := module) (2⁻¹ : ℂ) • h₁
  refine ⟨h₀, ?_⟩
  have := finiteDimensional_ker F x
  exact .of_injective (LinearMap.codRestrict (F.toFun x).ker LinearMap.id h₀) fun v w h =>
    congrArg Subtype.val h

/-- **Majorana modes**: with a particle-hole symmetry `C` of square `1` that fixes a point the
pairing of `C v` and `F w` is antisymmetric, as it vanishes for `v = w`. -/
theorem inner_op_toFun : ∀ {τ : EquivariantTwist} {H : TwistedHilbertBundle τ} (F : H.OddFredholm)
    (e : τ.extension.carrier) (x : τ.space), τ.antilinearSign (τ.extension.ext.rightHom e) = -1 →
    τ.paritySign (τ.extension.ext.rightHom e) = -1 → e * e = 1 →
    τ.act (τ.extension.ext.rightHom e) x = x → ∀ v, ⟪H.op e x v, F.toFun x v⟫_ℂ = 0 := by
  intro τ H F e x he hc hee hx v
  have h₁ := H.inner_op e x (H.op e x v) (F.toFun x v)
  have h₂ := H.op_mul e e x v
  have h₃ := F.op_toFun e x v
  have h₄ : ⟪F.toFun x v, H.op e x v⟫_ℂ = ⟪v, F.toFun x (H.op e x v)⟫_ℂ :=
    (F.isSelfAdjoint x).isSymmetric _ _
  rw [hx, hee, H.op_one] at h₂
  rw [hx, hc] at h₃
  rw [← h₂, he, h₃] at h₁
  simp only [signConj, show (-1 : ℤˣ) ≠ 1 by decide, if_false, inner_conj_symm] at h₁
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_smul, one_smul,
    inner_neg_right, ← h₄] at h₁
  have h₅ : ⟪F.toFun x v, H.op e x v⟫_ℂ = 0 := by linear_combination -(1 / 2 : ℂ) * h₁
  rw [← inner_conj_symm, h₅, map_zero]

end Families

/-! ### Bundles over a point -/

section Point

variable {k : KleinGroup} {a b : ℤˣ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]

/-- The bundle over a point of a Hilbert space with an operator for the symmetry and a gradation. -/
def pointBundle (R : E →L[ℝ] E) (G : E →L[ℂ] E) (h₁ : ∀ v w, ⟪R v, R w⟫_ℂ = signConj k.1 ⟪v, w⟫_ℂ)
    (h₂ : ∀ v, R (R v) = (signCircle (signPairing a b k k) : ℂ) • v) (h₃ : IsSelfAdjoint G)
    (h₄ : ∀ v, G (G v) = v) (h₅ : ∀ v, R (G v) = ((k.2 : ℤ) : ℂ) • G (R v)) :
    TwistedHilbertBundle (kleinTwist k a b) where
  fiber := E
  op := kleinOp k a b R
  op_mul e e' x v := kleinOp_mul (map_smul_of_inner h₁) h₂ e e' x _ v
  op_inl := kleinOp_inl
  op_lift := kleinOp_lift
  inner_op := inner_kleinOp h₁
  grading := ContinuousMap.const _ G
  isSelfAdjoint_grading _ := h₃
  grading_grading _ := h₄
  op_grading := kleinOp_comm h₅

/-- **A real line**: over a point with time reversal of square `1` complex conjugation of the
complex numbers is an example. -/
theorem exists_real_line : ∃ H : TwistedHilbertBundle (kleinTwist timeReversal 1 1),
    Module.finrank ℂ H.fiber = 1 :=
  ⟨pointBundle (E := ℂ) Complex.conjCLE.toContinuousLinearMap 1
    (fun v w => by simp [signConj, timeReversal, mul_comm]) (fun _ => by simp [signPairing])
    (.one _) (fun _ => rfl) fun _ => by simp [timeReversal], Module.finrank_self ℂ⟩

/-- With time reversal of square `-1` there is no line. -/
theorem finrank_ne_one : ∀ H : TwistedHilbertBundle (kleinTwist timeReversal (-1) 1),
    Module.finrank ℂ H.fiber ≠ 1 := by
  intro H h
  have hk := kramers H (kleinLift _ _ _) PUnit.unit rfl ((kleinLift_mul_self _ _ _).trans
    (congrArg _ (by simp [signPairing, timeReversal, signCircle]))) rfl
  obtain ⟨v, hv, hs⟩ := finrank_eq_one_iff'.1 h
  obtain ⟨c, hc⟩ := hs (H.op (kleinLift _ _ _) PUnit.unit v)
  have h₁ := hk v
  rw [← hc, inner_smul_right] at h₁
  rcases mul_eq_zero.1 h₁ with h₂ | h₂
  · rw [h₂, zero_smul] at hc
    have h₃ := H.norm_op (kleinLift _ _ _) PUnit.unit v
    rw [← hc, norm_zero] at h₃
    exact hv (norm_eq_zero.1 h₃.symm)
  · exact hv (inner_self_eq_zero.1 h₂)

end Point

/-! ### The group -/

section Group

open FredholmK

/-- **Over a point without symmetries the group is that of the integers**, by the index. -/
theorem exists_index : ∀ {τ : EquivariantTwist} [Subsingleton τ.sym] [Subsingleton τ.space]
    (x : τ.space), ∃ e : FredholmK τ ≃+ ℤ, ∀ P : TwistedFredholm τ, e (mk P) =
      Module.finrank ℂ ↥(Module.End.eigenspace (P.bundle.grading x).toLinearMap 1 ⊓
        (P.operator.toFun x).ker) -
      Module.finrank ℂ ↥(Module.End.eigenspace (P.bundle.grading x).toLinearMap (-1) ⊓
        (P.operator.toFun x).ker) :=
  fun x => ⟨.ofBijective (indexAt x) (bijective_indexAt x), indexAt_mk x⟩

/-- **Every class is the class of one family.** -/
theorem exists_mk_eq : ∀ {τ : EquivariantTwist} (a : FredholmK τ), ∃ P, mk P = a :=
  fun a => mk_surjective a

/-- **Invertible families have class zero.** -/
theorem mk_of_isUnit : ∀ {τ : EquivariantTwist} {P : TwistedFredholm τ},
    (∀ x, IsUnit (P.operator.toFun x)) → mk P = 0 :=
  fun h => mk_eq_zero_of_isUnit h

/-- On a bundle with fibres of finite dimension all families have one class. -/
theorem mk_eq_of_finiteDimensional : ∀ {τ : EquivariantTwist} (H : TwistedHilbertBundle τ)
    [FiniteDimensional ℂ H.fiber] (F F' : H.OddFredholm), mk ⟨H, F⟩ = mk ⟨H, F'⟩ :=
  fun _ _ F F' => (FredholmK.mk_eq_of_finiteDimensional F).trans
    (FredholmK.mk_eq_of_finiteDimensional F').symm

/-- **A class of infinite order**: no multiple of the class of a line vanishes. -/
theorem exists_nsmul_ne_zero : ∃ P : TwistedFredholm (.ofSpace PUnit),
    Module.finrank ℂ P.bundle.fiber = 1 ∧ ∀ n : ℕ, n ≠ 0 → n • mk P ≠ 0 := by
  refine ⟨⟨.line _, 0⟩, Module.finrank_self ℂ, fun n hn h => hn ?_⟩
  have := congrArg (indexAt PUnit.unit) h
  rw [map_nsmul, indexAt_line, map_zero, nsmul_one] at this
  exact_mod_cast this

/-- Even and odd lines have different classes. -/
theorem exists_line_ne : ∃ P Q : TwistedFredholm (.ofSpace PUnit),
    Module.finrank ℂ P.bundle.fiber = 1 ∧ Module.finrank ℂ Q.bundle.fiber = 1 ∧ mk P ≠ mk Q := by
  let F : (TwistedHilbertBundle.line (.ofSpace PUnit)).OddFredholm := 0
  refine ⟨⟨_, F⟩, ⟨_, F.opposite⟩, Module.finrank_self ℂ, Module.finrank_self ℂ, fun h => ?_⟩
  have := congrArg (indexAt PUnit.unit) h
  rw [mk_opposite, map_neg, indexAt_line] at this
  exact absurd this (by decide)

/-- The even lines over a point on which a unitary symmetry of order two acts by a sign. -/
def signLine (s : ℤˣ) : TwistedHilbertBundle (kleinTwist 1 1 1) :=
  pointBundle (E := ℂ) (((s : ℤ) : ℝ) • .id ℝ ℂ) 1
    (fun _ _ => by rcases Int.units_eq_one_or s with rfl | rfl <;> simp [signConj])
    (fun _ => by rcases Int.units_eq_one_or s with rfl | rfl <;> simp [signPairing])
    (.one _) (fun _ => rfl) fun _ => by simp

instance (s : ℤˣ) : FiniteDimensional ℂ (signLine s).fiber :=
  inferInstanceAs (FiniteDimensional ℂ ℂ)

/-- **Representations**: even lines on which a symmetry of order two acts by different signs have
different classes. -/
theorem exists_sign_line_ne : ∃ P Q : TwistedFredholm (kleinTwist 1 1 1),
    Module.finrank ℂ P.bundle.fiber = 1 ∧ Module.finrank ℂ Q.bundle.fiber = 1 ∧
      (∀ x v, P.bundle.grading x v = v) ∧ (∀ x v, Q.bundle.grading x v = v) ∧ mk P ≠ mk Q := by
  let f : FredholmK (kleinTwist 1 1 1) →+ ℤ :=
    eigenIndex (e := kleinLift 1 1 1) (x := PUnit.unit) rfl rfl rfl 1
  have ho (s : ℤˣ) (v : ℂ) : (signLine s).op (kleinLift 1 1 1) PUnit.unit v = ((s : ℤ) : ℂ) * v :=
    (kleinOp_kleinLift _ _).trans (by
      show (((s : ℤ) : ℝ)) • v = _
      simp)
  have h₀ {s : ℂ} {t : ℤˣ} (h : s = -1 ∨ t = -1) :
      TwistedFredholm.kernelAt ⟨signLine t, 0⟩ PUnit.unit s ⊓
        (signLine t).eigenvectors PUnit.unit (e := kleinLift 1 1 1) rfl 1 = ⊥ := by
    refine eq_bot_iff.2 fun (v : ℂ) hv => ?_
    obtain ⟨⟨h₁, -⟩, h₂⟩ := (TwistedFredholm.mem_kernelAt_inf _ _).1 hv
    have h₃ : v = s * v := h₁
    have h₄ : ((t : ℤ) : ℂ) * v = 1 * v := (ho t v).symm.trans h₂
    have h₅ : v = 0 := by
      refine self_eq_neg.1 ?_
      rcases h with rfl | rfl
      · rwa [neg_one_mul] at h₃
      · simpa [eq_comm] using h₄
    exact (Submodule.mem_bot ℂ).2 h₅
  have h₁ : f (mk ⟨signLine 1, 0⟩) = 1 := by
    refine (eigenIndex_mk _ _ _ _ _).trans ?_
    have h₁ : TwistedFredholm.kernelAt ⟨signLine 1, 0⟩ PUnit.unit 1 ⊓
        (signLine 1).eigenvectors PUnit.unit (e := kleinLift 1 1 1) rfl 1 = ⊤ :=
      eq_top_iff.2 fun (v : ℂ) _ => (TwistedFredholm.mem_kernelAt_inf _ _).2
        ⟨⟨(one_mul v).symm, rfl⟩, (ho 1 v).trans (by rw [Units.val_one, Int.cast_one]; rfl)⟩
    rw [h₀ (.inl rfl), h₁, finrank_top, finrank_bot,
      show Module.finrank ℂ (signLine 1).fiber = 1 from Module.finrank_self ℂ]
    rfl
  have h₂ : f (mk ⟨signLine (-1), 0⟩) = 0 := by
    refine (eigenIndex_mk _ _ _ _ _).trans ?_
    rw [h₀ (.inr rfl), h₀ (.inr rfl), sub_self]
  refine ⟨⟨signLine 1, 0⟩, ⟨signLine (-1), 0⟩, Module.finrank_self ℂ, Module.finrank_self ℂ,
    fun _ _ => rfl, fun _ _ => rfl, fun h => ?_⟩
  rw [h, h₂] at h₁
  exact zero_ne_one h₁

/-- On a line over a point every self-adjoint operator is equivariant. -/
theorem isField_line {A : C(PUnit.{1}, (TwistedHilbertBundle.line (.ofSpace PUnit)).fiber →L[ℂ]
    (TwistedHilbertBundle.line (.ofSpace PUnit)).fiber)} (h : ∀ x, IsSelfAdjoint (A x)) :
    (TwistedHilbertBundle.line (.ofSpace PUnit)).IsField A :=
  ⟨h, fun e x v => op_apply_of_subsingleton _ (A x) e x v⟩

/-- The half-infinite chain of Su, Schrieffer and Heeger in its two phases: with the hopping within
the cells, or with that between them, which leaves the first site alone. -/
def chain (b : Bool) : (TwistedHilbertBundle.line (.ofSpace PUnit)).Hopping where
  onsite := 0
  intra := bif b then 1 else 0
  inter := bif b then 0 else 1
  onsite_isField := isField_line fun _ => .zero _
  intra_isField := isField_line fun _ => by cases b; exacts [.zero _, .one _]
  inter_isField := isField_line fun _ => by cases b; exacts [.one _, .zero _]
  onsite_grading _ _ := by simp
  intra_grading _ _ := by cases b <;> simp
  inter_grading _ _ := by cases b <;> simp
  onsite_intra _ _ := by simp
  onsite_inter _ _ := by simp
  intra_inter _ _ := by cases b <;> simp
  inter_intra _ _ := by cases b <;> simp
  sum_sq _ _ := by cases b <;> simp
  isCompactOperator _ := isCompactOperator_of_finiteDimensional _

/-- **An edge mode**: in one phase of the chain the class is that of the line at its end, in the
other it is zero. -/
theorem cls_chain : (chain false).cls = mk ⟨.line _, 0⟩ ∧ (chain true).cls = 0 :=
  ⟨(chain false).cls_eq_mk (fun _ => rfl) _ fun _ => rfl, (chain true).cls_eq_zero fun _ => rfl⟩

/-- **Two families on one bundle need not be homotopic.** -/
theorem exists_mk_ne : ∃ (H : TwistedHilbertBundle (.ofSpace PUnit)) (F F' : H.OddFredholm),
    mk ⟨H, F⟩ ≠ mk ⟨H, F'⟩ :=
  ⟨(TwistedHilbertBundle.line _).chain, (chain false).operator, (chain true).operator, fun h => by
    have := congrArg (indexAt PUnit.unit) ((cls_chain.1.symm.trans h).trans cls_chain.2)
    rw [indexAt_line, map_zero] at this
    exact one_ne_zero this⟩

end Group


/-! ### Karoubi's group, and values -/

section Values

open FredholmK

/-- **Over a compact Hausdorff space this is Karoubi's group**: the class of a family is the
difference of its two gradations. -/
theorem existsUnique_karoubiK : ∀ (τ : EquivariantTwist) [τ.kernel.FiniteIndex]
    [CompactSpace τ.space] [T2Space τ.space],
    ∃! Ψ : KaroubiK τ ≃+ FredholmK τ, ∀ (P : TwistedFredholm τ) (T : GradationTriple τ),
      P.HasDifference T → Ψ (KaroubiK.mk T) = mk P :=
  fun τ => existsUnique_addEquiv τ

/-- **Real K-theory of the torus of momenta**: the groups of the eight real classes. -/
theorem nonempty_equiv_higherKR : ∀ {d : ℕ} {σ : LatticeSymmetry d} {L : CartanLabel} {s : ZMod 8},
    σ.IsProductWithClass L → L.degree = Sum.inl s →
    Nonempty (FredholmK σ.twist ≃+ higherKR s.val σ.realTorus ∅ (Set.mapsTo_empty _ _)) := by
  intro d σ L s h hs
  obtain ⟨Ψ, -⟩ := (existsUnique_addEquiv σ.twist).exists
  exact (LatticeSymmetry.karoubiK_classGroups_real h hs).1.map Ψ.symm.trans

/-- **Complex K-theory of the torus of momenta**: the groups of the two complex classes. -/
theorem nonempty_equiv_higherK : ∀ {d : ℕ} {σ : LatticeSymmetry d} {L : CartanLabel} {s : ZMod 2},
    σ.IsProductWithClass L → L.degree = Sum.inr s →
    Nonempty (FredholmK σ.twist ≃+ higherK s.val (BrillouinTorus σ.translations) ∅) := by
  intro d σ L s h hs
  obtain ⟨Ψ, -⟩ := (existsUnique_addEquiv σ.twist).exists
  exact (LatticeSymmetry.karoubiK_classGroups_complex h hs).1.map Ψ.symm.trans

/-- **Three values**: rank and Chern number for class A over a plane, rank and the invariant of
quantum spin Hall insulators for class AII over a plane, the winding number for class AIII over a
line. -/
theorem fredholmK_values :
    (∀ {σ : LatticeSymmetry 2}, σ.IsProductWithClass .A → Nonempty (FredholmK σ.twist ≃+ ℤ × ℤ)) ∧
    (∀ {σ : LatticeSymmetry 2}, σ.IsProductWithClass (.real .AII) →
      Nonempty (FredholmK σ.twist ≃+ ℤ × ZMod 2)) ∧
    ∀ {σ : LatticeSymmetry 1}, σ.IsProductWithClass .AIII → Nonempty (FredholmK σ.twist ≃+ ℤ) := by
  refine ⟨fun {σ} h => ?_, fun {σ} h => ?_, fun {σ} h => ?_⟩ <;>
  obtain ⟨Ψ, -⟩ := (existsUnique_addEquiv σ.twist).exists
  exacts [(LatticeSymmetry.karoubiK_plane_A h).map Ψ.symm.trans,
    (LatticeSymmetry.karoubiK_plane_AII h).map Ψ.symm.trans,
    (LatticeSymmetry.karoubiK_line_AIII h).map Ψ.symm.trans]

end Values

/-! ### The two gradations of a family -/

section Difference

variable {τ : EquivariantTwist} {H : TwistedHilbertBundle τ} (F : H.OddFredholm) (x : τ.space)

/-- A function of an operator multiplies the kernel by its value at zero. -/
theorem cfc_apply_of_ker {f : ℝ → ℝ} (hf : Continuous f) {v : H.fiber} (h : F.toFun x v = 0) :
    cfc f (F.toFun x) v = (f 0 : ℂ) • v := by
  have h₁ := map_cfc_of_intertwine (A := (0 : ℂ →L[ℂ] ℂ)) (.zero _) (F.isSelfAdjoint x)
    (W := (ContinuousLinearMap.toSpanSingleton ℂ v).restrictScalars ℝ) (fun z => by simp [h]) hf 1
  simpa [cfc_apply_zero] using h₁.symm

/-- The second gradation is the opposite of the first one on the kernel. -/
theorem rotated_of_ker {v : H.fiber} (h : F.toFun x v = 0) : F.rotated x v = -H.grading x v := by
  rw [← F.turned_id]
  show -(H.grading x (cfc (fun t => Real.cos (Real.pi * t)) (F.toFun x) v) +
    cfc (fun t => Real.sin (Real.pi * t)) (F.toFun x) v) = _
  rw [cfc_apply_of_ker F x (by fun_prop) h, cfc_apply_of_ker F x (by fun_prop) h]
  simp

/-- The second gradation is the first one if the operators are involutions. -/
theorem rotated_of_involution (h : F.toFun x * F.toFun x = 1) : F.rotated x = H.grading x := by
  have hF := F.isSelfAdjoint x
  have hs (t : ℝ) (ht : t ∈ spectrum ℝ (F.toFun x)) : t = 1 ∨ t = -1 := by
    have h₁ := spectrum.pow_mem_pow (F.toFun x) 2 ht
    rw [sq (F.toFun x), h] at h₁
    rcases subsingleton_or_nontrivial (H.fiber →L[ℂ] H.fiber) with _ | _
    · rw [spectrum.of_subsingleton] at h₁
      exact h₁.elim
    · rw [spectrum.one_eq] at h₁
      exact mul_self_eq_one_iff.1 ((sq t).symm.trans h₁)
  have h₁ : cfc (fun t => Real.cos (Real.pi * t)) (F.toFun x) = -1 := by
    rw [cfc_congr (g := fun _ => -1) fun t ht => ?_, cfc_const _ _, map_neg, map_one]
    rcases hs t ht with rfl | rfl <;> simp
  have h₂ : cfc (fun t => Real.sin (Real.pi * t)) (F.toFun x) = 0 := by
    rw [cfc_congr (g := fun _ => 0) fun t ht => ?_, cfc_const_zero]
    rcases hs t ht with rfl | rfl <;> simp
  rw [← F.turned_id]
  show -(H.grading x * cfc (fun t => Real.cos (Real.pi * t)) (F.toFun x) +
    cfc (fun t => Real.sin (Real.pi * t)) (F.toFun x)) = _
  rw [h₁, h₂]
  simp

/-- **An example**: the difference of the zero operator on a line over a point is the line with two
opposite gradations. -/
theorem hasDifference_line :
    TwistedFredholm.HasDifference ⟨.line (.ofSpace PUnit), 0⟩ (lineTriple 1 (-1)) := by
  have hr (x : PUnit) (v : ℂ) : TwistedHilbertBundle.OddFredholm.rotated
      (0 : (TwistedHilbertBundle.line (.ofSpace PUnit)).OddFredholm) x v = -v :=
    rotated_of_ker _ _ rfl
  refine ⟨lineCoord 1 (-1), fun _ => bijective_lineCoord.1, continuous_lineCoord, fun z x v => ?_,
    fun x v => ?_, fun x v => ?_, fun x w hw => ?_⟩
  · exact (lineCoord_op z v).trans ((TwistedHilbertBundle.line (.ofSpace PUnit)).op_inl z x _).symm
  · exact (lineCoord_first v).trans (by simp; rfl)
  · exact (lineCoord_second v).trans (Eq.trans (by simp; rfl) (hr x _).symm)
  · obtain ⟨v, hv⟩ := bijective_lineCoord.2 w
    have h : w = 0 := inner_self_eq_zero.1 ((congrArg (fun u : ℂ => ⟪u, w⟫_ℂ) hv.symm).trans (hw v))
    rw [h, map_zero, map_zero]

/-- **The difference of involutions is zero**: its two gradations agree. -/
theorem second_eq_first : ∀ {τ : EquivariantTwist} {P : TwistedFredholm τ} {T : GradationTriple τ},
    P.HasDifference T → (∀ x, P.operator.toFun x * P.operator.toFun x = 1) →
    ∀ x v, T.second.toFun x v = T.first.toFun x v := by
  rintro τ P T ⟨ψ, h₁, -, -, h₄, h₅, -⟩ h x v
  exact h₁ x (by rw [h₄, h₅, rotated_of_involution _ _ (h x)])

/-- **The difference of zero operators**: the second gradation is the opposite of the first. -/
theorem second_eq_neg_first : ∀ {τ : EquivariantTwist} {P : TwistedFredholm τ}
    {T : GradationTriple τ}, P.HasDifference T → (∀ x v, P.operator.toFun x v = 0) →
    ∀ x v, T.second.toFun x v = -T.first.toFun x v := by
  rintro τ P T ⟨ψ, h₁, -, -, h₄, h₅, -⟩ h x v
  exact h₁ x (by rw [map_neg, h₄, h₅, rotated_of_ker _ _ (h x _)])

/-- **The kernel lies in the difference**: its dimension is at most the rank of the difference. -/
theorem finrank_ker_le : ∀ {τ : EquivariantTwist} {P : TwistedFredholm τ}
    {T : GradationTriple τ}, P.HasDifference T → ∀ x, Module.finrank ℂ (P.operator.toFun x).ker ≤
      Module.finrank ℂ (T.toTwistedBundle.bundle.E x) := by
  rintro τ P T ⟨ψ, h₁, -, -, h₄, h₅, h₆⟩ x
  have hf : FiniteDimensional ℂ (T.toTwistedBundle.bundle.E x) := by
    obtain ⟨W, _, _, _, U, φ, φ', -, hx, h, -⟩ := T.toTwistedBundle.bundle.locallyTrivial x
    exact .of_injective (φ x) (Function.LeftInverse.injective (h x hx))
  have := finiteDimensional_ker P.operator x
  let K := LinearMap.range (ψ x)
  refine (LinearMap.finrank_le_finrank_of_injective
    (f := K.orthogonalProjectionOnto.toLinearMap.comp (Submodule.subtype (P.operator.toFun x).ker))
    (LinearMap.ker_eq_bot.1 ((Submodule.eq_bot_iff _).2 fun v hv => Subtype.ext ?_))).trans
      (LinearMap.finrank_range_le _)
  have hK : (v : P.bundle.fiber) ∈ Kᗮ := Submodule.orthogonalProjectionOnto_eq_zero_iff.1 hv
  have h := h₆ x v fun w => (Submodule.mem_orthogonal _ _).1 hK _ ⟨w, rfl⟩
  rw [rotated_of_ker P.operator x v.2] at h
  have h₀ : P.bundle.grading x v = 0 := by linear_combination (norm := module) (-(2⁻¹ : ℂ)) • h
  show (v : P.bundle.fiber) = 0
  rw [← P.bundle.grading_grading x v, h₀, map_zero]

end Difference

end FurtherNotions.TwistedFredholmSanity

/-! ### Sums, negatives and equality of classes -/

namespace Supplements.TwistedFredholmSanity

open FurtherNotions FurtherNotions.FredholmK

/-- **The sum of two classes** is the class of the direct sum of the families. -/
theorem exists_isDirectSum : ∀ {τ : EquivariantTwist} (P Q : TwistedFredholm τ),
    ∃ R : TwistedFredholm τ, R.IsDirectSum P Q ∧ mk R = mk P + mk Q := fun P Q =>
  have h : (P.prod Q).IsDirectSum P Q := TwistedFredholm.isDirectSum_iff.2 (.refl _)
  ⟨P.prod Q, h, mk_eq_add h⟩

/-- **The negative of a class**: the opposite operators on the bundle with the opposite
gradation. -/
theorem exists_neg : ∀ {τ : EquivariantTwist} (P : TwistedFredholm τ), ∃ (Q : TwistedFredholm τ)
    (u : P.bundle.fiber ≃ₗᵢ[ℂ] Q.bundle.fiber),
      (∀ x v, Q.bundle.grading x (u v) = -u (P.bundle.grading x v)) ∧
      (∀ x v, Q.operator.toFun x (u v) = -u (P.operator.toFun x v)) ∧ mk Q = -mk P :=
  fun P => ⟨⟨P.bundle.opposite, P.operator.opposite⟩, .refl ℂ P.bundle.fiber, fun _ _ => rfl,
    fun _ _ => rfl, mk_opposite P.operator⟩

/-- **When two families have one class**: if and only if they become homotopic, up to a unitary
equivalence, when families of involutions are added. -/
theorem mk_eq_mk_iff : ∀ {τ : EquivariantTwist} {P Q : TwistedFredholm τ}, mk P = mk Q ↔
    ∃ R R' P' Q' : TwistedFredholm τ, (∀ x, R.operator.toFun x * R.operator.toFun x = 1) ∧
      (∀ x, R'.operator.toFun x * R'.operator.toFun x = 1) ∧ P'.IsDirectSum P R ∧
        Q'.IsDirectSum Q R' ∧ P'.Homotopic Q' :=
  FredholmK.mk_eq_mk_iff

end Supplements.TwistedFredholmSanity

end
