import Canon.Lemmas.DerivedGeometry.EtaleLift.AdjoinOdd
import Canon.Lemmas.DerivedGeometry.EtaleLift.AdjoinVariables
import Mathlib.RingTheory.Regular.RegularSequence

/-!
# Homology after killing a regular sequence of cycles of degree zero

For a list `F₁, …, Fₘ` of cycles of degree zero of a cdga `A`, attach generators `y₁, …, yₘ` of
degree one with `d yᵢ = Fᵢ`.  If each `Fᵢ` is injective on the homology of `A` modulo the previous
ones, the homology of the result is the homology of `A` modulo all of them, in every degree.

## Main definitions

* `CommDGAlgCat.homogeneousCycles A q`, `CommDGAlgCat.homogeneousBoundaries A q`.
* `CommDGAlgCat.relationCycles A I q`: cycles that vanish in homology modulo an ideal `I`.
* `CommDGAlgCat.IsHomologyQuotient f I`: `f` identifies homology with that quotient.
* `CommDGAlgCat.adjoinAlong l f`: attaching the generators.

## Main results

* `CommDGAlgCat.isHomologyQuotient_adjoinAlong`.
-/

universe u v

open CategoryTheory

namespace CommDGAlgCat

variable {k : Type u} [CommRing k] {A B : CommDGAlgCat.{v} k}

variable (A) in
/-- The cycles of degree `q`. -/
def homogeneousCycles (q : ℤ) : Submodule k A.obj.carrier :=
  A.obj.deg q ⊓ LinearMap.ker A.obj.d

variable (A) in
/-- The boundaries of degree `q`. -/
def homogeneousBoundaries (q : ℤ) : Submodule k A.obj.carrier :=
  (A.obj.deg (q + 1)).map A.obj.d

theorem mem_homogeneousCycles {q : ℤ} {z : A.obj.carrier} :
    z ∈ homogeneousCycles A q ↔ z ∈ A.obj.deg q ∧ A.obj.d z = 0 :=
  Iff.rfl

theorem mem_homogeneousBoundaries {q : ℤ} {z : A.obj.carrier} :
    z ∈ homogeneousBoundaries A q ↔ ∃ w ∈ A.obj.deg (q + 1), A.obj.d w = z :=
  Iff.rfl

/-- A boundary is a cycle. -/
theorem homogeneousBoundaries_le_cycles (q : ℤ) :
    homogeneousBoundaries A q ≤ homogeneousCycles A q := by
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨by simpa using A.obj.d_mem hw, A.obj.d_d w⟩

/-- A cycle times a cycle of degree zero is a cycle. -/
theorem mul_zeroCycle_mem_cycles {q : ℤ} {z : A.obj.carrier} (hz : z ∈ homogeneousCycles A q)
    (c : zeroCycles A) : z * c.1 ∈ homogeneousCycles A q := by
  refine ⟨by simpa using SetLike.mul_mem_graded hz.1 c.2.1, ?_⟩
  show A.obj.d (z * c.1) = 0
  rw [A.obj.d_mul c.1 hz.1, (mem_homogeneousCycles.1 hz).2, c.2.2, zero_mul,
    mul_zero, smul_zero, add_zero]

/-- A boundary times a cycle of degree zero is a boundary. -/
theorem mul_zeroCycle_mem_boundaries {q : ℤ} {z : A.obj.carrier}
    (hz : z ∈ homogeneousBoundaries A q) (c : zeroCycles A) :
    z * c.1 ∈ homogeneousBoundaries A q := by
  obtain ⟨w, hw, rfl⟩ := hz
  refine ⟨w * c.1, by simpa using SetLike.mul_mem_graded hw c.2.1, ?_⟩
  rw [A.obj.d_mul c.1 hw, c.2.2, mul_zero, smul_zero, add_zero]

/-- The image of a cycle is a cycle. -/
theorem map_mem_cycles (f : A ⟶ B) {q : ℤ} {z : A.obj.carrier}
    (hz : z ∈ homogeneousCycles A q) : f.hom.toAlgHom z ∈ homogeneousCycles B q :=
  ⟨f.hom.map_mem hz.1, by
    show B.obj.d (f.hom.toAlgHom z) = 0
    rw [← f.hom.map_d, (mem_homogeneousCycles.1 hz).2, map_zero]⟩

/-- The image of a boundary is a boundary. -/
theorem map_mem_boundaries (f : A ⟶ B) {q : ℤ} {z : A.obj.carrier}
    (hz : z ∈ homogeneousBoundaries A q) : f.hom.toAlgHom z ∈ homogeneousBoundaries B q := by
  obtain ⟨w, hw, rfl⟩ := hz
  exact ⟨f.hom.toAlgHom w, f.hom.map_mem hw, (f.hom.map_d w).symm⟩

variable (A) in
/-- The cycles of degree `q` that vanish in homology modulo an ideal of the cycles of degree
zero. -/
noncomputable def relationCycles (I : Ideal (zeroCycles A)) (q : ℤ) : Submodule k A.obj.carrier :=
  homogeneousBoundaries A q ⊔
    homogeneousCycles A q * (I.restrictScalars k).map (zeroCycles A).val.toLinearMap

theorem boundaries_le_relationCycles (I : Ideal (zeroCycles A)) (q : ℤ) :
    homogeneousBoundaries A q ≤ relationCycles A I q :=
  le_sup_left

theorem mul_mem_relationCycles {I : Ideal (zeroCycles A)} {q : ℤ} {z : A.obj.carrier}
    (hz : z ∈ homogeneousCycles A q) {c : zeroCycles A} (hc : c ∈ I) :
    z * c.1 ∈ relationCycles A I q :=
  Submodule.mem_sup_right (Submodule.mul_mem_mul hz ⟨c, hc, rfl⟩)

/-- To show that a linear condition holds on the relations, check it on boundaries and on
products. -/
theorem relationCycles_le {I : Ideal (zeroCycles A)} {q : ℤ} {M : Submodule k A.obj.carrier}
    (hb : homogeneousBoundaries A q ≤ M)
    (hm : ∀ z ∈ homogeneousCycles A q, ∀ c ∈ I, z * (c : zeroCycles A).1 ∈ M) :
    relationCycles A I q ≤ M := by
  refine sup_le hb (Submodule.mul_le.2 fun z hz _ hc => ?_)
  obtain ⟨c, hc, rfl⟩ := hc
  exact hm z hz c hc

theorem relationCycles_mono {I J : Ideal (zeroCycles A)} (h : I ≤ J) (q : ℤ) :
    relationCycles A I q ≤ relationCycles A J q :=
  relationCycles_le (boundaries_le_relationCycles J q) fun _ hz _ hc =>
    mul_mem_relationCycles hz (h hc)

theorem relationCycles_le_cycles (I : Ideal (zeroCycles A)) (q : ℤ) :
    relationCycles A I q ≤ homogeneousCycles A q :=
  relationCycles_le (homogeneousBoundaries_le_cycles q) fun _ hz c _ =>
    mul_zeroCycle_mem_cycles hz c

/-- A map identifies the homology of its target with that of its source modulo an ideal. -/
structure IsHomologyQuotient (f : A ⟶ B) (I : Ideal (zeroCycles A)) : Prop where
  /-- Every cycle of the target is homologous to the image of one. -/
  surjective : ∀ q, ∀ x ∈ homogeneousCycles B q,
    ∃ z ∈ homogeneousCycles A q, x - f.hom.toAlgHom z ∈ homogeneousBoundaries B q
  /-- The image of a cycle bounds exactly when it vanishes modulo the ideal. -/
  mem_boundaries_iff : ∀ q, ∀ z ∈ homogeneousCycles A q,
    (f.hom.toAlgHom z ∈ homogeneousBoundaries B q ↔ z ∈ relationCycles A I q)

/-- The identity is the quotient by the zero ideal. -/
theorem isHomologyQuotient_id : IsHomologyQuotient (𝟙 A) ⊥ where
  surjective q x hx := ⟨x, hx, by
    show x - x ∈ _
    rw [sub_self]
    exact zero_mem _⟩
  mem_boundaries_iff q z _ := by
    refine ⟨fun h => boundaries_le_relationCycles _ _ h, fun h => ?_⟩
    refine relationCycles_le (M := homogeneousBoundaries A q) le_rfl (fun w _ c hc => ?_) h
    rw [Ideal.mem_bot] at hc
    simp [hc]

/-- Killing one more element that is injective on the homology modulo the ideal. -/
theorem IsHomologyQuotient.adjoinOdd {f : A ⟶ B} {I : Ideal (zeroCycles A)}
    (hf : IsHomologyQuotient f I) (F : zeroCycles A)
    (hF : ∀ q, ∀ z ∈ homogeneousCycles A q,
      z * F.1 ∈ relationCycles A I q → z ∈ relationCycles A I q) :
    IsHomologyQuotient (f ≫ toAdjoinOdd (zeroCyclesMap f F)) (I ⊔ Ideal.span {F}) := by
  set G := zeroCyclesMap f F with hGdef
  have hG : G.1 = f.hom.toAlgHom F.1 := rfl
  have hι : ∀ z : A.obj.carrier, (f ≫ toAdjoinOdd G).hom.toAlgHom z =
      (⟨f.hom.toAlgHom z, 0⟩ : OddExtension B) := fun z => rfl
  -- The element `G` is injective on the homology of `B`.
  have hreg : ∀ q, ∀ x ∈ homogeneousCycles B q,
      x * G.1 ∈ homogeneousBoundaries B q → x ∈ homogeneousBoundaries B q := by
    intro q x hx hxG
    obtain ⟨z, hz, hxz⟩ := hf.surjective q x hx
    have h₁ : f.hom.toAlgHom (z * F.1) ∈ homogeneousBoundaries B q := by
      have := sub_mem hxG (mul_zeroCycle_mem_boundaries hxz G)
      rwa [sub_mul, sub_sub_cancel, hG, ← map_mul] at this
    have h₂ := hF q z hz ((hf.mem_boundaries_iff q _ (mul_zeroCycle_mem_cycles hz F)).1 h₁)
    simpa using add_mem hxz ((hf.mem_boundaries_iff q z hz).2 h₂)
  refine ⟨fun q x hx => ?_, fun q z hz => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨⟨hxa, hxb⟩, hdx⟩ := hx
    have hd₁ : B.obj.d x.fst + degreeSign B x.snd * G.1 = 0 :=
      congrArg OddExtension.fst (show OddExtension.d G x = 0 from hdx)
    have hd₂ : B.obj.d x.snd = 0 :=
      congrArg OddExtension.snd (show OddExtension.d G x = 0 from hdx)
    have hxb' : x.snd ∈ B.obj.deg (q - 1) := hxb
    -- The coefficient of the new generator bounds.
    obtain ⟨w, hw, hwd⟩ := hreg (q - 1) x.snd ⟨hxb', hd₂⟩ (by
      have hneg : x.snd * G.1 = ((q - 1).negOnePow : ℤ) • (degreeSign B x.snd * G.1) := by
        rw [degreeSign_apply hxb', smul_mul_assoc, smul_smul, ← Units.val_mul,
          Int.units_mul_self, Units.val_one, one_smul]
      rw [hneg, eq_neg_of_add_eq_zero_right hd₁]
      refine zsmul_mem (neg_mem (mem_homogeneousBoundaries.2 ⟨x.fst, ?_, rfl⟩)) _
      rw [sub_add_cancel]
      exact hxa)
    rw [sub_add_cancel] at hw
    set a := x.fst - degreeSign B w * G.1 with hadef
    have ha : a ∈ homogeneousCycles B q := by
      refine ⟨sub_mem hxa ?_, ?_⟩
      · rw [degreeSign_apply hw]
        simpa using SetLike.mul_mem_graded (zsmul_mem hw (q.negOnePow : ℤ)) G.2.1
      · show B.obj.d a = 0
        rw [← hwd, degreeSign_d, neg_mul, ← eq_neg_iff_add_eq_zero, neg_neg] at hd₁
        rw [hadef, map_sub, OddExtension.d_mul_cycle, hd₁, sub_self]
    obtain ⟨z, hz, w', hw', hwd'⟩ := hf.surjective q a ha
    refine ⟨z, hz, (⟨w', w⟩ : OddExtension B),
      OddExtension.mem_deg.2 ⟨hw', by rwa [add_sub_cancel_right]⟩, ?_⟩
    show OddExtension.d G ⟨w', w⟩ =
      (show OddExtension B from x) + -(⟨f.hom.toAlgHom z, 0⟩ : OddExtension B)
    refine OddExtension.ext ?_ ?_
    · show B.obj.d w' + degreeSign B w * G.1 = x.fst + -f.hom.toAlgHom z
      rw [hwd', hadef]
      abel
    · show B.obj.d w = x.snd + -(0 : B.obj.carrier)
      rw [hwd, neg_zero, add_zero]
  · rw [hι] at h
    obtain ⟨bb, hbb, hdb⟩ := h
    obtain ⟨b, b'⟩ : OddExtension B := bb
    obtain ⟨hb, hb'⟩ := OddExtension.mem_deg.1 hbb
    rw [add_sub_cancel_right] at hb'
    have h₁ : B.obj.d b + degreeSign B b' * G.1 = f.hom.toAlgHom z :=
      congrArg OddExtension.fst hdb
    have h₂ : B.obj.d b' = 0 := congrArg OddExtension.snd hdb
    have hcyc : degreeSign B b' ∈ homogeneousCycles B q := by
      rw [degreeSign_apply hb']
      exact zsmul_mem (mem_homogeneousCycles.2 ⟨hb', h₂⟩) _
    obtain ⟨z₁, hz₁, hbd⟩ := hf.surjective q _ hcyc
    have h₃ : f.hom.toAlgHom (z - z₁ * F.1) ∈ homogeneousBoundaries B q := by
      rw [map_sub, map_mul, ← hG, ← h₁, add_sub_assoc, ← sub_mul]
      exact add_mem ⟨b, hb, rfl⟩ (mul_zeroCycle_mem_boundaries hbd G)
    have h₄ := (hf.mem_boundaries_iff q _ (sub_mem hz (mul_zeroCycle_mem_cycles hz₁ F))).1 h₃
    simpa using add_mem (relationCycles_mono le_sup_left q h₄) (mul_mem_relationCycles hz₁
      ((le_sup_right : Ideal.span {F} ≤ I ⊔ Ideal.span {F}) (Ideal.mem_span_singleton_self F)))
  · intro h
    refine relationCycles_le (M := (homogeneousBoundaries (CommDGAlgCat.adjoinOdd G) q).comap
      (f ≫ toAdjoinOdd G).hom.toAlgHom.toLinearMap) ?_ (fun w hw c hc => ?_) h
    · exact fun w hw => map_mem_boundaries (f ≫ toAdjoinOdd G) hw
    obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := Submodule.mem_sup.1 hc
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hc₂
    rw [Submodule.mem_comap]
    show (f ≫ toAdjoinOdd G).hom.toAlgHom (w * (c₁ + r * F).1) ∈ _
    rw [show (c₁ + r * F).1 = c₁.1 + r.1 * F.1 from rfl, mul_add, map_add, ← mul_assoc]
    refine add_mem ?_ ?_
    · have h := (hf.mem_boundaries_iff q _ (mul_zeroCycle_mem_cycles hw c₁)).2
        (mul_mem_relationCycles hw hc₁)
      exact map_mem_boundaries (toAdjoinOdd G) h
    · have hwr := map_mem_cycles f (mul_zeroCycle_mem_cycles hw r)
      rw [hι]
      refine ⟨(⟨0, degreeSign B (f.hom.toAlgHom (w * r.1))⟩ : OddExtension B),
        OddExtension.mem_deg.2 ⟨zero_mem _, ?_⟩, ?_⟩
      · rw [add_sub_cancel_right, degreeSign_apply hwr.1]
        exact zsmul_mem hwr.1 _
      · refine OddExtension.ext (B := B) ?_ ?_
        · show B.obj.d 0 + degreeSign B (degreeSign B _) * G.1 = f.hom.toAlgHom (w * r.1 * F.1)
          rw [map_zero, zero_add, degreeSign_degreeSign, hG, ← map_mul]
        · show B.obj.d (degreeSign B _) = 0
          rw [degreeSign_apply hwr.1, map_zsmul, LinearMap.mem_ker.1 hwr.2, smul_zero]

/-- Attach generators of degree one bounding the images of the elements of a list, one after the
other. -/
noncomputable def adjoinAlong :
    List (zeroCycles A) → ∀ {B : CommDGAlgCat.{v} k}, (A ⟶ B) → Σ C : CommDGAlgCat.{v} k, A ⟶ C
  | [], B, f => ⟨B, f⟩
  | F :: l, _, f => adjoinAlong l (f ≫ toAdjoinOdd (zeroCyclesMap f F))

/-- **The homology after killing a regular sequence.** -/
theorem isHomologyQuotient_adjoinAlong (l : List (zeroCycles A)) {f : A ⟶ B}
    {I : Ideal (zeroCycles A)} (hf : IsHomologyQuotient f I)
    (hl : ∀ (i : ℕ) (hi : i < l.length) (q : ℤ), ∀ z ∈ homogeneousCycles A q,
      z * (l[i]).1 ∈ relationCycles A (I ⊔ Ideal.ofList (l.take i)) q →
        z ∈ relationCycles A (I ⊔ Ideal.ofList (l.take i)) q) :
    IsHomologyQuotient (adjoinAlong l f).2 (I ⊔ Ideal.ofList l) := by
  induction l generalizing B I with
  | nil =>
    rw [Ideal.ofList_nil, sup_bot_eq]
    exact hf
  | cons F l ih =>
    rw [Ideal.ofList_cons, ← sup_assoc]
    refine ih (hf.adjoinOdd F fun q z hz h => ?_) fun i hi q z hz h => ?_
    · have := hl 0 (Nat.succ_pos _) q z hz
      simp only [List.take_zero, Ideal.ofList_nil, sup_bot_eq, List.getElem_cons_zero] at this
      exact this h
    · have := hl (i + 1) (by simpa using hi) q z hz
      simp only [List.take_succ_cons, Ideal.ofList_cons, List.getElem_cons_succ,
        ← sup_assoc] at this
      exact this h

end CommDGAlgCat
