import Canon.BlobComplex.Circle
import Canon.BlobComplex.Circle.Evaluation.Sanity
import Canon.BlobComplex.Configuration.Sanity
import Canon.CategoryTheory.Linear.HochschildComplex.Sanity
import Canon.Lemmas.Blob.CircleHomology
import Canon.Lemmas.ChainFactorization.Circle.WholeCircle
import Canon.Lemmas.ChainFactorization.CircleBlob.WholeCircleBlob
import Canon.Lemmas.CategoryTheory.Linear.SingleObj
import Canon.Models.ChainFactorization.BlobGluing.CircleCut
import Mathlib.Algebra.DualNumber

/-!
# Tests for the blob complex of the circle

* Nested and disjoint arcs form configurations, also when they touch; overlapping and repeated
  ones do not.
* Degree zero is the space of fields; the boundary of a one-blob diagram is its field, that of
  a two-blob diagram forgets one arc at a time with opposite signs; exchanging two arcs changes
  the sign.
* Over the rationals as a category with one object, a field with a mark labelled by `1` minus
  the field without marks is allowed on an arc around the mark and is not zero, while the field
  without marks is not allowed; so the one-blob boundary is not zero.
* Arcs meeting at one end or at both ends form configurations, as do nested arcs sharing an end.
* No mark may lie at an end of an arc, and on nested arcs the inner one imposes the relation: a
  field killed by the outer arc alone is not allowed on the pair.
* In the terms of the complex, over the dual numbers: touching, nested and meeting arcs with two
  infinitesimal marks each give diagrams that are not zero, the exchanged diagram is the negative,
  overlapping arcs and marks at ends give zero, and the two differentials of a concrete diagram
  compose to zero, neither vanishing.
* The homology of degree zero is that of the coefficient algebra modulo commutators; the homology
  of degree one of the dual numbers is not zero.
* If the whole circle were a blob, every cycle of positive degree would bound, so it must be left
  out.  Without it those labels are the ones of the blob complex.
* A whole-circle blob recording the point where it is cut adds only diagrams in the circle cut
  there, and every cycle of those bounds among them: leaving such blobs out loses nothing.
* In a configuration the twigs are the arcs with no arc strictly inside.
* The configurations of arcs are exactly the blob configurations of the circle as a manifold:
  cutting at the ends, inner arcs first, gives a compatible decomposition, and conversely.
-/

noncomputable section

namespace BlobComplex.Circle.Sanity

open CategoryTheory Set UnitAddCircle Classical

attribute [local instance] SingleObj.linearOfAlgebra

universe u v w

/-- The arc of length `ℓ` from the class of `a`. -/
def arc (a ℓ : ℝ) (h₀ : 0 < ℓ) (h₁ : ℓ < 1) : Arc := ⟨(a : UnitAddCircle), ℓ, h₀, h₁⟩

theorem mem_arc_iff {a ℓ t : ℝ} {h₀ : 0 < ℓ} {h₁ : ℓ < 1} (ha : a ≤ t) (ht : t < a + 1) :
    (t : UnitAddCircle) ∈ (arc a ℓ h₀ h₁).toSet ↔ t ≤ a + ℓ := by
  rw [Arc.mem_toSet, show offset (arc a ℓ h₀ h₁).start (t : UnitAddCircle) = t - a from
    offset_eq (by linarith) (by linarith) (by
      show (a : UnitAddCircle) + ((t - a : ℝ) : UnitAddCircle) = _
      rw [← AddCircle.coe_add, add_sub_cancel])]
  exact ⟨fun h => by simp only [arc] at h; linarith, fun h => by simp only [arc]; linarith⟩

theorem mem_interior_arc {a ℓ t : ℝ} {h₀ : 0 < ℓ} {h₁ : ℓ < 1} (ha : a < t) (ht : t < a + ℓ) :
    (t : UnitAddCircle) ∈ interior (arc a ℓ h₀ h₁).toSet :=
  interior_maximal
    (show (fun u : ℝ => (u : UnitAddCircle)) '' Ioo a (a + ℓ) ⊆ (arc a ℓ h₀ h₁).toSet from
      fun _ ⟨u, hu, e⟩ => e ▸ (mem_arc_iff hu.1.le (by linarith [hu.2])).2 hu.2.le)
    (QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo) ⟨t, ⟨ha, ht⟩, rfl⟩

/-- An open set of the circle inside a finite one is empty. -/
theorem eq_empty_of_isOpen_of_subset_finite {U F : Set UnitAddCircle} (hU : IsOpen U)
    (hF : F.Finite) (h : U ⊆ F) : U = ∅ := by
  rcases isClopen_iff.1 ⟨(hF.subset h).isClosed, hU⟩ with e | e
  · exact e
  · refine absurd (hF.subset (e ▸ h)) (Set.infinite_univ_iff.2 ?_)
    exact .of_injective (fun t : Ico (0 : ℝ) 1 => (t.1 : UnitAddCircle)) fun s t hst =>
      Subtype.ext ((AddCircle.coe_eq_coe_iff_of_mem_Ico (a := (0 : ℝ)) (by simp)
        (by simp)).1 hst)

/-- Two nested arcs form a configuration. -/
theorem isConfiguration_nested :
    IsConfiguration ![arc (1 / 4) (1 / 4) (by norm_num) (by norm_num),
      arc (1 / 8) (1 / 2) (by norm_num) (by norm_num)] := by
  refine ⟨fun i j h => ?_, fun i j hij => ?_⟩
  · fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; have := congrArg Arc.length h; norm_num [arc] at this)
  have hs : (arc (1 / 4) (1 / 4) (by norm_num) (by norm_num)).toSet ⊆
      (arc (1 / 8) (1 / 2) (by norm_num) (by norm_num)).toSet := by
    rintro _ ⟨t, ht, rfl⟩
    simp only [arc, mem_Icc] at ht
    show ((1 / 4 : ℝ) : UnitAddCircle) + (t : UnitAddCircle) ∈ _
    rw [← AddCircle.coe_add, mem_arc_iff (by linarith) (by linarith)]
    linarith
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact Or.inr (Or.inl hs) |
    exact Or.inr (Or.inr hs)

/-- Two disjoint arcs form a configuration. -/
theorem isConfiguration_disjoint :
    IsConfiguration ![arc 0 (1 / 4) (by norm_num) (by norm_num),
      arc (1 / 2) (1 / 4) (by norm_num) (by norm_num)] := by
  have hd : Disjoint (arc 0 (1 / 4) (by norm_num) (by norm_num)).toSet
      (arc (1 / 2) (1 / 4) (by norm_num) (by norm_num)).toSet := Set.disjoint_left.2 fun x hx hy => by
    obtain ⟨t, ht, rfl⟩ := hy
    simp only [arc, mem_Icc] at ht
    have hx' : ((1 / 2 + t : ℝ) : UnitAddCircle) ∈
        (arc 0 (1 / 4) (by norm_num) (by norm_num)).toSet := by
      rw [AddCircle.coe_add]; exact hx
    rw [mem_arc_iff (by linarith) (by linarith)] at hx'
    linarith
  have hne : arc 0 (1 / 4) (by norm_num) (by norm_num) ≠
      arc (1 / 2) (1 / 4) (by norm_num) (by norm_num) := fun e => hd.ne
    (Set.Nonempty.ne_empty ⟨_, (mem_arc_iff (t := 0) le_rfl (by norm_num)).2 (by norm_num)⟩)
    (congrArg Arc.toSet e)
  refine ⟨fun i j h => ?_, fun i j hij => ?_⟩
  · fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h hne | exact absurd h.symm hne
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij |
    exact Or.inl (hd.mono interior_subset interior_subset) |
    exact Or.inl (hd.symm.mono interior_subset interior_subset)

/-- Two overlapping arcs form none. -/
theorem not_isConfiguration_overlapping :
    ¬ IsConfiguration ![arc 0 (1 / 2) (by norm_num) (by norm_num),
      arc (1 / 4) (1 / 2) (by norm_num) (by norm_num)] := fun h => by
  rcases h.2 0 1 (by decide) with h | h | h
  · exact Set.disjoint_left.1 h (mem_interior_arc (t := 3 / 8) (by norm_num) (by norm_num))
      (mem_interior_arc (t := 3 / 8) (by norm_num) (by norm_num))
  · have := h ((mem_arc_iff (t := 0) (by norm_num) (by norm_num)).2 (by norm_num))
    have h' : ((1 : ℝ) : UnitAddCircle) ∈ (arc (1 / 4) (1 / 2) (by norm_num) (by norm_num)).toSet := by
      rw [show ((1 : ℝ) : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle) from
        (AddCircle.coe_period 1).trans (by simp)]
      exact this
    have := (mem_arc_iff (by norm_num) (by norm_num)).1 h'
    norm_num at this
  · have := h ((mem_arc_iff (t := 3 / 4) (by norm_num) (by norm_num)).2 (by norm_num))
    have := (mem_arc_iff (by norm_num) (by norm_num)).1 this
    norm_num at this

/-- A repeated arc is not allowed. -/
theorem not_isConfiguration_repeated (J : Arc) : ¬ IsConfiguration ![J, J] := fun h => by
  have := h.1 (a₁ := 0) (a₂ := 1) rfl
  simp at this

variable (k : Type w) [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C]
  [CategoryTheory.Linear k C]

/-- With no arcs every field is allowed. -/
theorem blobLabels_empty (B : Fin 0 → Arc) : blobLabels k C B = ⊤ :=
  eq_top_iff.2 fun x _ => (mem_blobLabels k).2 ⟨fun _ _ i => i.elim0, fun i => i.elim0⟩

/-- Degree zero is the space of fields. -/
theorem exists_equiv_fields :
    ∃ e : (blobComplex k C).X 0 ≃ₗ[k] Fields k C, ∀ x, e (gen k ![] x) = x := by
  have hB : IsConfiguration (![] : Fin 0 → Arc) := ⟨Function.injective_of_subsingleton _, fun i => i.elim0⟩
  let φ : Diagrams k C 0 →ₗ[k] Fields k C := DirectSum.toModule k _ _ fun B => Submodule.subtype _
  have hφ : orderRelations k C 0 ≤ LinearMap.ker φ := Submodule.span_le.2 (by
    rintro _ ⟨B, σ, x, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_zsmul]
    simp only [φ, DirectSum.toModule_lof, Subsingleton.elim σ 1, map_one, Units.val_one, one_zsmul]
    exact sub_self _)
  let ψ : Fields k C →ₗ[k] Chains k C 0 := (orderRelations k C 0).mkQ ∘ₗ
    DirectSum.lof k _ (fun B : Config 0 => ↥(blobLabels k C B.1)) ⟨![], hB⟩ ∘ₗ
      LinearMap.codRestrict _ LinearMap.id (fun x => by rw [blobLabels_empty]; trivial)
  refine ⟨LinearEquiv.ofLinearMap (orderRelations k C 0 |>.liftQ φ hφ) ψ (LinearMap.ext fun x => ?_)
    (Submodule.linearMap_qext _ (DirectSum.linearMap_ext k fun B => LinearMap.ext fun x => ?_)),
    fun x => ?_⟩
  · show φ (DirectSum.lof k _ (fun B : Config 0 => ↥(blobLabels k C B.1)) ⟨![], hB⟩
      ⟨x, by rw [blobLabels_empty]; trivial⟩) = x
    simp [φ]
  · obtain rfl : B = ⟨![], hB⟩ := Subsingleton.elim _ _
    show ψ (φ (DirectSum.lof k _ (fun B : Config 0 => ↥(blobLabels k C B.1)) ⟨![], hB⟩ x)) =
      Submodule.Quotient.mk (DirectSum.lof k _ (fun B : Config 0 => ↥(blobLabels k C B.1)) ⟨![], hB⟩ x)
    rw [show φ (DirectSum.lof k _ (fun B : Config 0 => ↥(blobLabels k C B.1)) ⟨![], hB⟩ x) = x.1 by
      simp [φ]]
    rfl
  · show Submodule.liftQ _ φ hφ (gen k ![] x) = x
    rw [show gen k ![] x = _ from gen_eq k ⟨![], hB⟩ ⟨x, by rw [blobLabels_empty]; trivial⟩,
      Submodule.liftQ_apply]
    simp [φ]

/-- The differential of the complex is the boundary. -/
theorem blobComplex_d (m : ℕ) :
    (blobComplex k C).d (m + 1) m = ModuleCat.ofHom (boundary k C m) :=
  (ChainComplex.of_d (fun m => ModuleCat.of k (Chains k C m))
    (fun m => ModuleCat.ofHom (boundary k C m)) m :)

/-- The boundary of a one-blob diagram is its field. -/
theorem boundary_one {J : Arc} {x : Fields k C} (hx : x ∈ blobLabels k C ![J]) :
    boundary k C 0 (gen k ![J] x) = gen k ![] x := by
  have hB : IsConfiguration ![J] :=
    ⟨Function.injective_of_subsingleton _, fun i j h => absurd (Subsingleton.elim i j) h⟩
  rw [boundary_gen k hB hx, Fin.sum_univ_one]
  rw [show (![J] ∘ Fin.succAbove 0 : Fin 0 → Arc) = ![] from Subsingleton.elim _ _]
  simp

/-- The boundary of a two-blob diagram. -/
theorem boundary_two {J K : Arc} {x : Fields k C} (hB : IsConfiguration ![J, K])
    (hx : x ∈ blobLabels k C ![J, K]) :
    boundary k C 1 (gen k ![J, K] x) = gen k ![K] x - gen k ![J] x := by
  rw [boundary_gen k hB hx, Fin.sum_univ_two]
  rw [show (![J, K] ∘ Fin.succAbove 0 : Fin 1 → Arc) = ![K] from funext fun i => by fin_cases i; rfl,
    show (![J, K] ∘ Fin.succAbove 1 : Fin 1 → Arc) = ![J] from funext fun i => by fin_cases i; rfl]
  simp [sub_eq_add_neg]

/-- In the complex the differential of a one-blob diagram forgets the blob. -/
theorem blobComplex_d_one {J : Arc} {x : Fields k C} (hx : x ∈ blobLabels k C ![J]) :
    (blobComplex k C).d 1 0 (gen k ![J] x) = gen k ![] x := by
  rw [blobComplex_d]
  exact boundary_one k hx

/-- In the complex the differential of a two-blob diagram forgets the first blob with the sign
plus and the second with the sign minus. -/
theorem blobComplex_d_two {J K : Arc} {x : Fields k C} (hB : IsConfiguration ![J, K])
    (hx : x ∈ blobLabels k C ![J, K]) :
    (blobComplex k C).d 2 1 (gen k ![J, K] x) = gen k ![K] x - gen k ![J] x := by
  rw [blobComplex_d]
  exact boundary_two k hB hx

/-- Exchanging two arcs changes the sign. -/
theorem gen_swap (J K : Arc) (x : Fields k C) : gen k ![K, J] x = -gen k ![J, K] x := by
  have h := gen_comp_perm k ![J, K] (Equiv.swap 0 1) x
  rw [show (![J, K] ∘ Equiv.swap 0 1 : Fin 2 → Arc) = ![K, J] from
    funext fun i => by fin_cases i <;> rfl, Equiv.Perm.sign_swap (by decide)] at h
  simpa using h

/-- The marking without marks. -/
def unmarked : Marking (SingleObj ℚ) := ⟨∅, LocallyConstant.const _ ⟨⟩⟩

/-- The marking with one mark, at `1/4`. -/
def marked : Marking (SingleObj ℚ) := ⟨{((1 / 4 : ℝ) : UnitAddCircle)}, LocallyConstant.const _ ⟨⟩⟩

/-- An arc with the mark at its middle. -/
def aroundMark : Arc := arc (1 / 8) (1 / 4) (by norm_num) (by norm_num)

/-- The mark labelled by `1` minus no mark. -/
def difference : Fields ℚ (SingleObj ℚ) :=
  marked.field ℚ (fun _ => (1 : ℚ)) - unmarked.field ℚ (fun _ => (1 : ℚ))

theorem offset_mark : offset aroundMark.start ((1 / 4 : ℝ) : UnitAddCircle) = 1 / 8 :=
  offset_eq (by norm_num) (by norm_num) (by
    show ((1 / 8 : ℝ) : UnitAddCircle) + ((1 / 8 : ℝ) : UnitAddCircle) = _
    rw [← AddCircle.coe_add]; norm_num)

theorem mid_aroundMark : aroundMark.mid = ((1 / 4 : ℝ) : UnitAddCircle) := by
  show ((1 / 8 : ℝ) : UnitAddCircle) + ((1 / 4 / 2 : ℝ) : UnitAddCircle) = _
  rw [← AddCircle.coe_add]; norm_num

theorem marked_avoids : marked.Avoids aroundMark := by
  constructor <;> intro h <;> have e := congrArg (offset aroundMark.start) (Finset.mem_singleton.1 h) <;>
    rw [offset_mark] at e
  · simp at e
  · rw [Arc.offset_finish] at e; norm_num [aroundMark, arc] at e

theorem unmarked_avoids : unmarked.Avoids aroundMark := by constructor <;> simp [unmarked]

theorem collapse_eq : (unmarked.collapse aroundMark unmarked_avoids).field ℚ
      (unmarked.collapseLabels aroundMark unmarked_avoids fun _ => (1 : ℚ)) =
    (marked.collapse aroundMark marked_avoids).field ℚ
      (marked.collapseLabels aroundMark marked_avoids fun _ => (1 : ℚ)) := by
  have hp : ∀ {M : Marking (SingleObj ℚ)} (hM : ∀ p ∈ M.points, p = ((1 / 4 : ℝ) : UnitAddCircle)),
      M.collapsePoints aroundMark = {aroundMark.mid} := fun hM => by
    ext p
    rw [Marking.mem_collapsePoints, Finset.mem_singleton, or_iff_left_iff_imp]
    rintro ⟨h, h'⟩
    rw [hM p h, offset_mark] at h'
    norm_num [aroundMark, arc] at h'
  refine Marking.field_ext ℚ ((hp (by simp [unmarked])).trans (hp (by simp [marked])).symm)
    (fun _ _ _ => rfl) fun x hx => ?_
  obtain rfl : x = aroundMark.mid := by
    rwa [show (unmarked.collapse aroundMark unmarked_avoids).points = _ from
      hp (by simp [unmarked]), Finset.mem_singleton] at hx
  rw [EvaluationSanity.collapse_none _ _ (by simp [unmarked]),
    EvaluationSanity.collapse_one _ _ ⟨_, Finset.mem_singleton_self _⟩
      (by rw [offset_mark]; norm_num [aroundMark, arc]) fun q hq _ => Finset.mem_singleton.1 hq]
  rfl

/-- The difference is allowed on the arc around the mark. -/
theorem difference_mem : difference ∈ blobLabels ℚ (SingleObj ℚ) ![aroundMark] := by
  refine (mem_blobLabels ℚ).2 ⟨fun M hM i => ?_, fun i _ => ?_⟩
  · fin_cases i
    show M.Avoids aroundMark
    by_contra h
    have h₁ : marked ≠ M := fun e => h (e ▸ marked_avoids)
    have h₂ : unmarked ≠ M := fun e => h (e ▸ unmarked_avoids)
    exact hM (by simp [difference, Marking.field, DirectSum.lof_eq_of,
      DirectSum.of_eq_of_ne, h₁.symm, h₂.symm])
  · fin_cases i
    show evaluateWithin ℚ aroundMark difference = 0
    rw [difference, map_sub, evaluateWithin_field ℚ marked_avoids, evaluateWithin_field ℚ unmarked_avoids,
      collapse_eq, sub_self]

/-- The difference is not zero. -/
theorem difference_ne_zero : difference ≠ 0 := fun h => by
  have : IsEmpty ↥unmarked.points := ⟨fun p => by simpa [unmarked] using p.2⟩
  have hne : marked ≠ unmarked := fun e => by
    have := congrArg Marking.points e
    simp [marked, unmarked] at this
  have := congrArg (fun x : Fields ℚ (SingleObj ℚ) => PiTensorProduct.lift
    (MultilinearMap.constOfIsEmpty ℚ _ (1 : ℚ)) (DirectSum.component ℚ _ _ unmarked x)) h
  simp [difference, Marking.field, DirectSum.component.of, hne] at this

/-- The field without marks is not allowed on the arc. -/
theorem unmarked_not_mem :
    unmarked.field ℚ (fun _ => (1 : ℚ)) ∉ blobLabels ℚ (SingleObj ℚ) ![aroundMark] := fun h => by
  have hz := ((mem_blobLabels ℚ).1 h).2 0 fun j _ => Subsingleton.elim _ _
  rw [show ![aroundMark] 0 = aroundMark from rfl, evaluateWithin_field ℚ unmarked_avoids] at hz
  have : Subsingleton ↥(unmarked.collapse aroundMark unmarked_avoids).points :=
    ⟨fun p q => Subtype.ext (by
      have h₁ := unmarked.mem_collapsePoints.1 p.2
      have h₂ := unmarked.mem_collapsePoints.1 q.2
      simp [unmarked] at h₁ h₂
      exact h₁.trans h₂.symm)⟩
  let q : ↥(unmarked.collapse aroundMark unmarked_avoids).points :=
    ⟨_, unmarked.mid_mem_collapsePoints aroundMark⟩
  have := congrArg (fun x : Fields ℚ (SingleObj ℚ) => PiTensorProduct.lift
    (show MultilinearMap ℚ (fun _ : ↥(unmarked.collapse aroundMark unmarked_avoids).points => ℚ) ℚ from
      MultilinearMap.ofSubsingleton ℚ ℚ ℚ q LinearMap.id)
    (DirectSum.component ℚ _ _ (unmarked.collapse aroundMark unmarked_avoids) x)) hz
  have hmid : unmarked.collapseLabels aroundMark unmarked_avoids (fun _ => (1 : ℚ)) q = (1 : ℚ) := by
    have := EvaluationSanity.collapse_none unmarked_avoids (fun _ => (1 : ℚ)) (by simp [unmarked])
    rw [Marking.wordAt, dif_pos q.2] at this
    exact ArrowWord.mk_injective this
  simp [Marking.field] at this
  have h10 : (1 : ℚ) = 0 := hmid.symm.trans this
  norm_num at h10

/-- So the boundary of a one-blob diagram need not vanish. -/
theorem boundary_ne_zero : boundary ℚ (SingleObj ℚ) 0 (gen ℚ ![aroundMark] difference) ≠ 0 := fun h => by
  rw [boundary_one ℚ difference_mem] at h
  obtain ⟨e, he⟩ := exists_equiv_fields ℚ (C := SingleObj ℚ)
  exact difference_ne_zero ((he difference).symm.trans ((congrArg e h).trans (map_zero e)))

/-- In the complex over the rationals the mark labelled `1` minus no mark, on an arc around the
mark, has a nonzero differential. -/
theorem blobComplex_d_difference_ne_zero :
    (blobComplex ℚ (SingleObj ℚ)).d 1 0 (gen ℚ ![aroundMark] difference) ≠ 0 := by
  rw [blobComplex_d]
  exact boundary_ne_zero

/-- The field without marks minus its evaluation on the arc around `1/4`. -/
def reduced : Fields ℚ (SingleObj ℚ) :=
  unmarked.field ℚ (fun _ => (1 : ℚ)) -
    evaluateWithin ℚ aroundMark (unmarked.field ℚ (fun _ => (1 : ℚ)))

/-- A field minus its evaluation is allowed on the arc of the evaluation. -/
theorem reduced_mem : reduced ∈ blobLabels ℚ (SingleObj ℚ) ![aroundMark] := by
  have hc : (unmarked.collapse aroundMark unmarked_avoids).Avoids aroundMark :=
    ⟨fun h => unmarked_avoids.1 ((Marking.mem_collapse_points_iff (Or.inl rfl)).1 h),
      fun h => unmarked_avoids.2
        ((Marking.mem_collapse_points_iff (Or.inr aroundMark.offset_finish.ge)).1 h)⟩
  refine (mem_blobLabels ℚ).2 ⟨fun M hM i => ?_, fun i _ => ?_⟩
  · fin_cases i
    show M.Avoids aroundMark
    by_contra h
    have h₁ : unmarked ≠ M := fun e => h (e ▸ unmarked_avoids)
    have h₂ : unmarked.collapse aroundMark unmarked_avoids ≠ M := fun e => h (e ▸ hc)
    refine hM ?_
    rw [reduced, evaluateWithin_field ℚ unmarked_avoids]
    simp [Marking.field, DirectSum.lof_eq_of, DirectSum.of_eq_of_ne, h₁.symm, h₂.symm]
  · fin_cases i
    show evaluateWithin ℚ aroundMark reduced = 0
    rw [reduced, map_sub,
      evaluateWithin_evaluateWithin_field ℚ subset_rfl unmarked_avoids unmarked_avoids, sub_self]

/-- The differential of the diagram of one blob with that field is the field, with the sign
plus. -/
theorem blobComplex_d_reduced :
    (blobComplex ℚ (SingleObj ℚ)).d 1 0 (gen ℚ ![aroundMark] reduced) = gen ℚ ![] reduced :=
  blobComplex_d_one ℚ reduced_mem

/-- Two arcs with only their ends in common form a configuration. -/
theorem isConfiguration_of_inter_finite {J K : Arc} (hne : J ≠ K)
    (h : (J.toSet ∩ K.toSet).Finite) : IsConfiguration ![J, K] := by
  have hd : Disjoint (interior J.toSet) (interior K.toSet) := by
    rw [Set.disjoint_iff_inter_eq_empty, ← interior_inter]
    exact eq_empty_of_isOpen_of_subset_finite isOpen_interior h interior_subset
  refine ⟨fun i j e => ?_, fun i j hij => ?_⟩
  · fin_cases i <;> fin_cases j <;> first | rfl | exact absurd e hne | exact absurd e.symm hne
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact Or.inl hd |
    exact Or.inl hd.symm

/-- Two arcs touching at an end form a configuration: their interiors are disjoint. -/
theorem isConfiguration_touching :
    IsConfiguration ![arc 0 (1 / 4) (by norm_num) (by norm_num),
      arc (1 / 4) (1 / 4) (by norm_num) (by norm_num)] := by
  refine isConfiguration_of_inter_finite (fun e => ?_)
    ((Set.finite_singleton ((1 / 4 : ℝ) : UnitAddCircle)).subset ?_)
  · have := (mem_arc_iff (t := 1 / 2) (by norm_num) (by norm_num)).1
      (e.symm ▸ (mem_arc_iff (a := 1 / 4) (ℓ := 1 / 4) (h₀ := by norm_num) (h₁ := by norm_num)
        (t := 1 / 2) (by norm_num) (by norm_num)).2 (by norm_num))
    norm_num at this
  rintro x ⟨hx, t, ht, rfl⟩
  simp only [arc, mem_Icc] at ht
  have hx' : ((1 / 4 + t : ℝ) : UnitAddCircle) ∈
      (arc 0 (1 / 4) (by norm_num) (by norm_num)).toSet := by
    rw [AddCircle.coe_add]; exact hx
  rw [mem_arc_iff (by linarith) (by linarith)] at hx'
  obtain rfl : t = 0 := by linarith
  simp [arc]

/-- Two halves of the circle, meeting at both ends, form a configuration. -/
theorem isConfiguration_halves :
    IsConfiguration ![arc 0 (1 / 2) (by norm_num) (by norm_num),
      arc (1 / 2) (1 / 2) (by norm_num) (by norm_num)] := by
  refine isConfiguration_of_inter_finite (fun e => ?_) ((Set.toFinite
    {((1 / 2 : ℝ) : UnitAddCircle), ((0 : ℝ) : UnitAddCircle)}).subset ?_)
  · have := (mem_arc_iff (t := 3 / 4) (by norm_num) (by norm_num)).1
      (e.symm ▸ (mem_arc_iff (a := 1 / 2) (ℓ := 1 / 2) (h₀ := by norm_num) (h₁ := by norm_num)
        (t := 3 / 4) (by norm_num) (by norm_num)).2 (by norm_num))
    norm_num at this
  rintro x ⟨hx, t, ht, rfl⟩
  simp only [arc, mem_Icc] at ht
  rcases ht.2.lt_or_eq with h | rfl
  · have hx' : ((1 / 2 + t : ℝ) : UnitAddCircle) ∈
        (arc 0 (1 / 2) (by norm_num) (by norm_num)).toSet := by
      rw [AddCircle.coe_add]; exact hx
    rw [mem_arc_iff (by linarith) (by linarith)] at hx'
    obtain rfl : t = 0 := by linarith
    simp [arc]
  · refine Or.inr ?_
    show ((1 / 2 : ℝ) : UnitAddCircle) + ((1 / 2 : ℝ) : UnitAddCircle) = _
    rw [← AddCircle.coe_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num]
    exact (AddCircle.coe_period 1).trans (by simp)

/-- Nested arcs may share an end. -/
theorem isConfiguration_nested_shared_end :
    IsConfiguration ![arc 0 (1 / 4) (by norm_num) (by norm_num),
      arc 0 (1 / 2) (by norm_num) (by norm_num)] := by
  refine ⟨fun i j h => ?_, fun i j hij => ?_⟩
  · fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; have := congrArg Arc.length h; norm_num [arc] at this)
  have hs : (arc 0 (1 / 4) (by norm_num) (by norm_num)).toSet ⊆
      (arc 0 (1 / 2) (by norm_num) (by norm_num)).toSet := fun x hx => by
    rw [Arc.mem_toSet] at hx ⊢
    exact hx.trans (by norm_num [arc])
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact Or.inr (Or.inl hs) |
    exact Or.inr (Or.inr hs)

/-- An arc starting at the mark. -/
def fromMark : Arc := arc (1 / 4) (1 / 4) (by norm_num) (by norm_num)

/-- A field with a mark at an end of an arc is not allowed. -/
theorem marked_not_mem :
    marked.field ℚ (fun _ => (1 : ℚ)) ∉ blobLabels ℚ (SingleObj ℚ) ![fromMark] := fun h => by
  refine (((mem_blobLabels ℚ).1 h).1 marked (fun hz => ?_) 0).1 (Finset.mem_singleton_self _)
  have : Subsingleton ↥marked.points :=
    ⟨fun p q => Subtype.ext ((Finset.mem_singleton.1 p.2).trans (Finset.mem_singleton.1 q.2).symm)⟩
  have := congrArg (PiTensorProduct.lift
    (show MultilinearMap ℚ (fun _ : ↥marked.points => ℚ) ℚ from
      MultilinearMap.ofSubsingleton ℚ ℚ ℚ ⟨_, Finset.mem_singleton_self _⟩ LinearMap.id)) hz
  simp [Marking.field, DirectSum.lof_eq_of] at this

/-- The marking with one mark, at `7/16`, beyond `aroundMark`. -/
def markedBeyond : Marking (SingleObj ℚ) :=
  ⟨{((7 / 16 : ℝ) : UnitAddCircle)}, LocallyConstant.const _ ⟨⟩⟩

/-- An arc around `aroundMark` and the mark beyond it. -/
def outer : Arc := arc 0 (1 / 2) (by norm_num) (by norm_num)

/-- The mark beyond labelled by `1` minus no mark. -/
def differenceBeyond : Fields ℚ (SingleObj ℚ) :=
  markedBeyond.field ℚ (fun _ => (1 : ℚ)) - unmarked.field ℚ (fun _ => (1 : ℚ))

theorem offset_beyond (J : Arc) (a : ℝ) (hJ : J.start = (a : UnitAddCircle)) (h₀ : a ≤ 7 / 16)
    (h₁ : 7 / 16 < a + 1) :
    offset J.start ((7 / 16 : ℝ) : UnitAddCircle) = 7 / 16 - a :=
  offset_eq (by linarith) (by linarith) (by rw [hJ, ← AddCircle.coe_add, add_sub_cancel])

theorem markedBeyond_avoids_outer : markedBeyond.Avoids outer := by
  constructor <;> intro h <;> have e := congrArg (offset outer.start) (Finset.mem_singleton.1 h) <;>
    rw [offset_beyond outer 0 rfl (by norm_num) (by norm_num)] at e
  · simp at e; norm_num at e
  · rw [Arc.offset_finish] at e; norm_num [outer, arc] at e

theorem markedBeyond_avoids : markedBeyond.Avoids aroundMark := by
  constructor <;> intro h <;>
    have e := congrArg (offset aroundMark.start) (Finset.mem_singleton.1 h) <;>
    rw [offset_beyond aroundMark (1 / 8) rfl (by norm_num) (by norm_num)] at e
  · simp at e; norm_num at e
  · rw [Arc.offset_finish] at e; norm_num [aroundMark, arc] at e

/-- On the pair the inner arc imposes the relation, so the difference is not allowed, although
the outer arc alone kills it. -/
theorem differenceBeyond_nested :
    evaluateWithin ℚ outer differenceBeyond = 0 ∧
      differenceBeyond ∉ blobLabels ℚ (SingleObj ℚ) ![aroundMark, outer] := by
  have houter : unmarked.Avoids outer := by constructor <;> simp [unmarked]
  constructor
  · have hp : ∀ {M : Marking (SingleObj ℚ)} (hM : ∀ p ∈ M.points, p = ((7 / 16 : ℝ) : UnitAddCircle)),
        M.collapsePoints outer = {outer.mid} := fun hM => by
      ext p
      rw [Marking.mem_collapsePoints, Finset.mem_singleton, or_iff_left_iff_imp]
      rintro ⟨h, h'⟩
      rw [hM p h, offset_beyond outer 0 rfl (by norm_num) (by norm_num)] at h'
      norm_num [outer, arc] at h'
    have e : (markedBeyond.collapse outer markedBeyond_avoids_outer).field ℚ
          (markedBeyond.collapseLabels outer markedBeyond_avoids_outer fun _ => (1 : ℚ)) =
        (unmarked.collapse outer houter).field ℚ
          (unmarked.collapseLabels outer houter fun _ => (1 : ℚ)) := by
      refine Marking.field_ext ℚ ((hp (by simp [markedBeyond])).trans (hp (by simp [unmarked])).symm)
        (fun _ _ _ => rfl) fun x hx => ?_
      obtain rfl : x = outer.mid := by
        rwa [show (markedBeyond.collapse outer markedBeyond_avoids_outer).points = _ from
          hp (by simp [markedBeyond]), Finset.mem_singleton] at hx
      rw [EvaluationSanity.collapse_one _ _ ⟨_, Finset.mem_singleton_self _⟩
          (by rw [offset_beyond outer 0 rfl (by norm_num) (by norm_num)]; norm_num [outer, arc])
          fun q hq _ => Finset.mem_singleton.1 hq,
        EvaluationSanity.collapse_none _ _ (by simp [unmarked])]
      rfl
    rw [differenceBeyond, map_sub, evaluateWithin_field ℚ markedBeyond_avoids_outer,
      evaluateWithin_field ℚ houter, e, sub_self]
  intro h
  have htwig : IsTwig ![aroundMark, outer] 0 := fun j hj => by
    fin_cases j
    · rfl
    · exfalso
      have := hj (show ((0 : ℝ) : UnitAddCircle) ∈ outer.toSet from
        (mem_arc_iff le_rfl (by norm_num)).2 (by norm_num))
      change ((0 : ℝ) : UnitAddCircle) ∈ aroundMark.toSet at this
      have h' : ((1 : ℝ) : UnitAddCircle) ∈ aroundMark.toSet := by
        rw [show ((1 : ℝ) : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle) from
          (AddCircle.coe_period 1).trans (by simp)]
        exact this
      have := (mem_arc_iff (by norm_num) (by norm_num)).1 h'
      norm_num at this
  have hz := ((mem_blobLabels ℚ).1 h).2 0 htwig
  rw [show ![aroundMark, outer] 0 = aroundMark from rfl, differenceBeyond, map_sub,
    evaluateWithin_field ℚ markedBeyond_avoids, evaluateWithin_field ℚ unmarked_avoids] at hz
  have hne : markedBeyond.collapse aroundMark markedBeyond_avoids ≠
      unmarked.collapse aroundMark unmarked_avoids := fun e => by
    have h7 : ((7 / 16 : ℝ) : UnitAddCircle) ∈
        (unmarked.collapse aroundMark unmarked_avoids).points := by
      rw [← e]
      refine markedBeyond.mem_collapsePoints.2 (Or.inr ⟨Finset.mem_singleton_self _, ?_⟩)
      rw [offset_beyond aroundMark (1 / 8) rfl (by norm_num) (by norm_num)]
      norm_num [aroundMark, arc]
    rcases unmarked.mem_collapsePoints.1 h7 with e | ⟨e, -⟩
    · have := congrArg (offset aroundMark.start) e
      rw [offset_beyond aroundMark (1 / 8) rfl (by norm_num) (by norm_num), Arc.offset_mid] at this
      norm_num [aroundMark, arc] at this
    · simp [unmarked] at e
  have : Subsingleton ↥(unmarked.collapse aroundMark unmarked_avoids).points :=
    ⟨fun p q => Subtype.ext (by
      have h₁ := unmarked.mem_collapsePoints.1 p.2
      have h₂ := unmarked.mem_collapsePoints.1 q.2
      simp [unmarked] at h₁ h₂
      exact h₁.trans h₂.symm)⟩
  let q : ↥(unmarked.collapse aroundMark unmarked_avoids).points :=
    ⟨_, unmarked.mid_mem_collapsePoints aroundMark⟩
  have := congrArg (fun x : Fields ℚ (SingleObj ℚ) => PiTensorProduct.lift
    (show MultilinearMap ℚ (fun _ : ↥(unmarked.collapse aroundMark unmarked_avoids).points => ℚ) ℚ from
      MultilinearMap.ofSubsingleton ℚ ℚ ℚ q LinearMap.id)
    (DirectSum.component ℚ _ _ (unmarked.collapse aroundMark unmarked_avoids) x)) hz
  have hmid : unmarked.collapseLabels aroundMark unmarked_avoids (fun _ => (1 : ℚ)) q = (1 : ℚ) := by
    have := EvaluationSanity.collapse_none unmarked_avoids (fun _ => (1 : ℚ)) (by simp [unmarked])
    rw [Marking.wordAt, dif_pos q.2] at this
    exact ArrowWord.mk_injective this
  simp [Marking.field, DirectSum.component.of, hne] at this
  exact one_ne_zero (α := ℚ) (hmid.symm.trans this)

/-! ### The terms of the complex -/

/-- A diagram of a configuration with a non-zero allowed field is a non-zero term of the complex. -/
theorem gen_ne_zero {m : ℕ} {B : Fin m → Arc} {x : Fields k C} (hB : IsConfiguration B)
    (hx : x ∈ blobLabels k C B) (h0 : x ≠ 0) :
    gen k B x ≠ (0 : (blobComplex k C).X m) := by
  let φ : Diagrams k C m →ₗ[k] Fields k C := DirectSum.toModule k _ _ fun B' =>
    ∑ σ : Equiv.Perm (Fin m), if B'.1 = B ∘ σ then
      (Equiv.Perm.sign σ : ℤ) • (blobLabels k C B'.1).subtype else 0
  have hφ : ∀ (B' : Config m) (y : ↥(blobLabels k C B'.1)),
      φ (DirectSum.lof k _ (fun B : Config m => ↥(blobLabels k C B.1)) B' y) =
        ∑ σ : Equiv.Perm (Fin m), if B'.1 = B ∘ σ then (Equiv.Perm.sign σ : ℤ) • y.1 else 0 := by
    intro B' y
    simp only [φ, DirectSum.toModule_lof, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    split_ifs <;> rfl
  have hle : orderRelations k C m ≤ LinearMap.ker φ := Submodule.span_le.2 (by
    rintro _ ⟨B', τ, y, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_zsmul, hφ, hφ, sub_eq_zero,
      Finset.smul_sum]
    refine Fintype.sum_equiv (Equiv.mulRight τ⁻¹) _ _ fun σ => ?_
    have hiff : B'.1 ∘ τ = B ∘ σ ↔ B'.1 = B ∘ (σ * τ⁻¹ : Equiv.Perm (Fin m)) := by
      constructor <;> intro h <;> funext i
      · simpa using congrFun h (τ⁻¹ i)
      · simpa using congrFun h (τ i)
    show (if B'.1 ∘ τ = B ∘ σ then (Equiv.Perm.sign σ : ℤ) • y.1 else 0) =
      (Equiv.Perm.sign τ : ℤ) • (if B'.1 = B ∘ (σ * τ⁻¹ : Equiv.Perm (Fin m)) then
        (Equiv.Perm.sign (σ * τ⁻¹) : ℤ) • y.1 else 0)
    by_cases h : B'.1 = B ∘ (σ * τ⁻¹ : Equiv.Perm (Fin m))
    · rw [if_pos (hiff.2 h), if_pos h, smul_smul, ← Units.val_mul, map_mul, Equiv.Perm.sign_inv,
        mul_comm (Equiv.Perm.sign τ), mul_assoc, Int.units_mul_self, mul_one]
    · rw [if_neg fun e => h (hiff.1 e), if_neg h, smul_zero])
  intro h
  have hg : gen k B x = (0 : Chains k C m) := h
  have h' := congrArg ((orderRelations k C m).liftQ φ hle) hg
  rw [gen_eq k ⟨B, hB⟩ ⟨x, hx⟩, Submodule.liftQ_apply, hφ, map_zero] at h'
  refine h0 (Eq.trans (Eq.symm ?_) h')
  rw [Fintype.sum_eq_single 1]
  · simp
  · exact fun σ hσ => if_neg fun e => hσ (Equiv.ext fun i => (hB.1 (congrFun e i)).symm)

/-- Diagrams of different blobs are independent. -/
theorem gen_one_injective {J K : Arc} (hne : J ≠ K) {x : Fields k C}
    (hJ : x ∈ blobLabels k C ![J]) (hK : x ∈ blobLabels k C ![K])
    (e : gen k ![J] x = gen k ![K] x) : x = 0 := by
  have h1 : ∀ J : Arc, IsConfiguration ![J] := fun J =>
    ⟨Function.injective_of_subsingleton _, fun i j h => absurd (Subsingleton.elim i j) h⟩
  let φ : Diagrams k C 1 →ₗ[k] Fields k C := DirectSum.toModule k _ _ fun B =>
    if B.1 = ![J] then (blobLabels k C B.1).subtype else 0
  have hφ : ∀ (B : Config 1) (y : ↥(blobLabels k C B.1)),
      φ (DirectSum.lof k _ (fun B : Config 1 => ↥(blobLabels k C B.1)) B y) =
        if B.1 = ![J] then y.1 else 0 := by
    intro B y
    simp only [φ, DirectSum.toModule_lof]
    split_ifs <;> rfl
  have hle : orderRelations k C 1 ≤ LinearMap.ker φ := Submodule.span_le.2 (by
    rintro _ ⟨B, σ, y, rfl⟩
    obtain rfl : σ = 1 := Subsingleton.elim _ _
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_zsmul, map_one, Units.val_one,
      one_zsmul, hφ, hφ, sub_eq_zero]
    rfl)
  have h := congrArg ((orderRelations k C 1).liftQ φ hle) e
  rw [gen_eq k ⟨![J], h1 J⟩ ⟨x, hJ⟩, gen_eq k ⟨![K], h1 K⟩ ⟨x, hK⟩, Submodule.liftQ_apply,
    Submodule.liftQ_apply, hφ, hφ, if_pos rfl, if_neg fun h => hne (congrFun h 0).symm] at h
  exact h

/-- The four marks, two in each of two halves. -/
def fourPoints : Finset UnitAddCircle :=
  {((1 / 16 : ℝ) : UnitAddCircle), ((1 / 8 : ℝ) : UnitAddCircle),
    ((9 / 16 : ℝ) : UnitAddCircle), ((5 / 8 : ℝ) : UnitAddCircle)}

/-- The marking with the four marks. -/
def fourMarks : Marking (SingleObj (DualNumber ℚ)) := ⟨fourPoints, LocallyConstant.const _ ⟨⟩⟩

/-- The four marks, each labelled by the infinitesimal. -/
def infinitesimals : Fields ℚ (SingleObj (DualNumber ℚ)) :=
  fourMarks.field ℚ fun _ => (DualNumber.eps : DualNumber ℚ)

theorem infinitesimals_ne_zero : infinitesimals ≠ 0 := fun h => by
  have := congrArg (fun x : Fields ℚ (SingleObj (DualNumber ℚ)) => PiTensorProduct.lift
    ((MultilinearMap.mkPiAlgebra ℚ ↥fourMarks.points ℚ).compLinearMap
      fun _ => (TrivSqZeroExt.sndHom ℚ ℚ : DualNumber ℚ →ₗ[ℚ] ℚ))
    (DirectSum.component ℚ _ _ fourMarks x)) h
  simp [infinitesimals, Marking.field] at this

theorem offset_coe {a t : ℝ} (h₀ : a ≤ t) (h₁ : t < a + 1) :
    offset (a : UnitAddCircle) (t : UnitAddCircle) = t - a :=
  offset_eq (by linarith) (by linarith) (by rw [← AddCircle.coe_add, add_sub_cancel])

theorem offset_coe' {a t : ℝ} (h₀ : t < a) (h₁ : a ≤ t + 1) :
    offset (a : UnitAddCircle) (t : UnitAddCircle) = t + 1 - a :=
  offset_eq (by linarith) (by linarith) (by
    rw [← AddCircle.coe_add, add_sub_cancel, AddCircle.coe_add_period])

/-- An arc through exactly two of the infinitesimal marks, none at its ends, evaluates them to
zero. -/
theorem infinitesimals_evaluate {J : Arc} (hJ : fourMarks.Avoids J) (p q : ↥fourMarks.points)
    (hpq : offset J.start p.1 < offset J.start q.1) (hq : offset J.start q.1 < J.length)
    (h : ∀ r ∈ fourMarks.points, offset J.start r < J.length → r = p.1 ∨ r = q.1) :
    evaluateWithin ℚ J infinitesimals = 0 := by
  rw [infinitesimals, evaluateWithin_field ℚ hJ]
  refine MultilinearMap.map_coord_zero _ ⟨_, fourMarks.mid_mem_collapsePoints J⟩ ?_
  obtain ⟨e₀, e₁, e⟩ := EvaluationSanity.collapse_two hJ
    (fun _ => (DualNumber.eps : DualNumber ℚ)) p q hpq hq h
  rw [Marking.wordAt, dif_pos (show J.mid ∈ (fourMarks.collapse J hJ).points from
    fourMarks.mid_mem_collapsePoints J)] at e
  refine (ArrowWord.mk_injective e).trans ?_
  simp only [eqToHom_refl, Category.id_comp, SingleObj.comp_as_mul]
  exact DualNumber.eps_mul_eps

/-- An arc avoids the marks if none has offset `0` or its length from the start. -/
theorem fourMarks_avoids {a ℓ : ℝ} {h₀ : 0 < ℓ} {h₁ : ℓ < 1}
    (hs : ∀ r ∈ fourPoints, offset (a : UnitAddCircle) r ≠ 0 ∧ offset (a : UnitAddCircle) r ≠ ℓ) :
    fourMarks.Avoids (arc a ℓ h₀ h₁) := by
  constructor <;> intro h
  · exact (hs _ h).1 (offset_self _)
  · exact (hs _ h).2 (Arc.offset_finish (arc a ℓ h₀ h₁))

/-- The first quarter and the first half contain the first two marks, the middle half and the
second half the other two. -/
theorem infinitesimals_killed {a ℓ : ℝ} {h₀ : 0 < ℓ} {h₁ : ℓ < 1}
    (ha : (a = 0 ∧ (ℓ = 1 / 4 ∨ ℓ = 1 / 2)) ∨ ((a = 1 / 4 ∨ a = 1 / 2) ∧ ℓ = 1 / 2)) :
    fourMarks.Avoids (arc a ℓ h₀ h₁) ∧ evaluateWithin ℚ (arc a ℓ h₀ h₁) infinitesimals = 0 := by
  rcases ha with ⟨rfl, hℓ⟩ | ⟨ha, rfl⟩
  · have o : ∀ t : ℝ, 0 ≤ t → t < 1 → offset ((0 : ℝ) : UnitAddCircle) t = t := fun t h h' => by
      rw [offset_coe h (by linarith), sub_zero]
    have hv : fourMarks.Avoids (arc 0 ℓ h₀ h₁) := fourMarks_avoids fun r hr => by
      simp only [fourPoints, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> rw [o _ (by norm_num) (by norm_num)] <;>
        rcases hℓ with rfl | rfl <;> norm_num
    refine ⟨hv, infinitesimals_evaluate hv ⟨((1 / 16 : ℝ) : UnitAddCircle), by simp [fourMarks, fourPoints]⟩
      ⟨((1 / 8 : ℝ) : UnitAddCircle), by simp [fourMarks, fourPoints]⟩ ?_ ?_ fun r hr => ?_⟩
    · simp only [arc]; rw [o _ (by norm_num) (by norm_num), o _ (by norm_num) (by norm_num)]
      norm_num
    · simp only [arc]; rw [o _ (by norm_num) (by norm_num)]
      rcases hℓ with rfl | rfl <;> norm_num
    · simp only [fourMarks, fourPoints, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> intro h
      · exact Or.inl rfl
      · exact Or.inr rfl
      all_goals
        exfalso
        simp only [arc] at h
        rw [o _ (by norm_num) (by norm_num)] at h
        rcases hℓ with rfl | rfl <;> norm_num at h
  · have hv : fourMarks.Avoids (arc a (1 / 2) h₀ h₁) := fourMarks_avoids fun r hr => by
      simp only [fourPoints, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases ha with rfl | rfl <;> rcases hr with rfl | rfl | rfl | rfl
      rotate_left 2
      on_goal 5 => rw [offset_coe (by norm_num) (by norm_num)]; norm_num
      on_goal 5 => rw [offset_coe (by norm_num) (by norm_num)]; norm_num
      on_goal 1 => rw [offset_coe (by norm_num) (by norm_num)]; norm_num
      on_goal 1 => rw [offset_coe (by norm_num) (by norm_num)]; norm_num
      all_goals rw [offset_coe' (by norm_num) (by norm_num)]; norm_num
    refine ⟨hv, infinitesimals_evaluate hv ⟨((9 / 16 : ℝ) : UnitAddCircle), by simp [fourMarks, fourPoints]⟩
      ⟨((5 / 8 : ℝ) : UnitAddCircle), by simp [fourMarks, fourPoints]⟩ ?_ ?_ fun r hr => ?_⟩
    · simp only [arc]; rcases ha with rfl | rfl <;>
        rw [offset_coe (by norm_num) (by norm_num), offset_coe (by norm_num) (by norm_num)] <;>
        norm_num
    · simp only [arc]; rcases ha with rfl | rfl <;>
        rw [offset_coe (by norm_num) (by norm_num)] <;> norm_num
    · simp only [fourMarks, fourPoints, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> intro h
      rotate_left 2
      · exact Or.inl rfl
      · exact Or.inr rfl
      all_goals
        exfalso
        simp only [arc] at h
        rcases ha with rfl | rfl <;>
          rw [offset_coe' (by norm_num) (by norm_num)] at h <;> norm_num at h

/-- A configuration of arcs each killing the infinitesimal marks allows them. -/
theorem infinitesimals_mem {m : ℕ} {B : Fin m → Arc}
    (h : ∀ i, fourMarks.Avoids (B i) ∧ evaluateWithin ℚ (B i) infinitesimals = 0) :
    infinitesimals ∈ blobLabels ℚ (SingleObj (DualNumber ℚ)) B := by
  refine (mem_blobLabels ℚ).2 ⟨fun M hM i => ?_, fun i _ => (h i).2⟩
  by_contra hi
  have hne : fourMarks ≠ M := fun e => hi (e ▸ (h i).1)
  exact hM (by simp [infinitesimals, Marking.field, DirectSum.lof_eq_of,
    DirectSum.of_eq_of_ne, hne.symm])

/-- The first half. -/
def leftHalf : Arc := arc 0 (1 / 2) (by norm_num) (by norm_num)

/-- The second half. -/
def rightHalf : Arc := arc (1 / 2) (1 / 2) (by norm_num) (by norm_num)

/-- The first quarter. -/
def leftQuarter : Arc := arc 0 (1 / 4) (by norm_num) (by norm_num)

/-- The half from `1/4`. -/
def middleHalf : Arc := arc (1 / 4) (1 / 2) (by norm_num) (by norm_num)

theorem infinitesimals_mem_halves :
    infinitesimals ∈ blobLabels ℚ (SingleObj (DualNumber ℚ)) ![leftHalf, rightHalf] :=
  infinitesimals_mem fun i => by fin_cases i <;> exact infinitesimals_killed (by norm_num)

/-- Two blobs touching at one end carry diagrams that are not zero in the complex. -/
theorem blobComplex_touching_ne_zero :
    gen ℚ ![leftQuarter, middleHalf] infinitesimals ≠
      (0 : (blobComplex ℚ (SingleObj (DualNumber ℚ))).X 2) := by
  refine gen_ne_zero ℚ (isConfiguration_of_inter_finite (fun e => ?_)
    ((Set.finite_singleton ((1 / 4 : ℝ) : UnitAddCircle)).subset ?_))
    (infinitesimals_mem fun i => by fin_cases i <;> exact infinitesimals_killed (by norm_num))
    infinitesimals_ne_zero
  · have := congrArg Arc.length e
    norm_num [leftQuarter, middleHalf, arc] at this
  rintro x ⟨hx, t, ht, rfl⟩
  simp only [middleHalf, arc, mem_Icc] at ht
  have hx' : ((1 / 4 + t : ℝ) : UnitAddCircle) ∈ leftQuarter.toSet := by
    rw [AddCircle.coe_add]; exact hx
  rw [leftQuarter, mem_arc_iff (by linarith) (by linarith)] at hx'
  obtain rfl : t = 0 := by linarith
  simp [middleHalf, arc]

/-- Two blobs meeting at both ends, and two nested blobs with an end in common, carry diagrams
that are not zero in the complex. -/
theorem blobComplex_halves_nested_ne_zero :
    gen ℚ ![leftHalf, rightHalf] infinitesimals ≠
        (0 : (blobComplex ℚ (SingleObj (DualNumber ℚ))).X 2) ∧
      gen ℚ ![leftQuarter, leftHalf] infinitesimals ≠
        (0 : (blobComplex ℚ (SingleObj (DualNumber ℚ))).X 2) :=
  ⟨gen_ne_zero ℚ isConfiguration_halves infinitesimals_mem_halves infinitesimals_ne_zero,
    gen_ne_zero ℚ isConfiguration_nested_shared_end
      (infinitesimals_mem fun i => by fin_cases i <;> exact infinitesimals_killed (by norm_num))
      infinitesimals_ne_zero⟩

/-- In the complex overlapping blobs carry nothing. -/
theorem blobComplex_overlapping (x : Fields k C) :
    gen k ![arc 0 (1 / 2) (by norm_num) (by norm_num),
        arc (1 / 4) (1 / 2) (by norm_num) (by norm_num)] x = (0 : (blobComplex k C).X 2) :=
  dif_neg fun h => not_isConfiguration_overlapping h.1

/-- In the complex a blob with a mark at its end carries nothing. -/
theorem blobComplex_end :
    gen ℚ ![fromMark] (marked.field ℚ fun _ => (1 : ℚ)) =
      (0 : (blobComplex ℚ (SingleObj ℚ)).X 1) :=
  dif_neg fun h => marked_not_mem h.2

/-- In the complex over the rationals the diagram with the two blobs exchanged is the negative. -/
theorem blobComplex_exchange :
    ∀ (C : Type) [Category.{0} C] [Preadditive C] [CategoryTheory.Linear ℚ C] (J K : Arc)
      (x : Fields ℚ C), gen ℚ ![K, J] x + gen ℚ ![J, K] x = (0 : (blobComplex ℚ C).X 2) :=
  fun _ _ _ _ J K x => (congrArg (· + _) (gen_swap ℚ J K x)).trans (neg_add_cancel _)

/-- On a concrete diagram of two blobs the first differential is not zero, nor is the second on
either of its terms, and their composite is zero. -/
theorem blobComplex_d_d_halves :
    let K := blobComplex ℚ (SingleObj (DualNumber ℚ))
    K.d 2 1 (gen ℚ ![leftHalf, rightHalf] infinitesimals) ≠ 0 ∧
      K.d 1 0 (gen ℚ ![rightHalf] infinitesimals) = gen ℚ ![] infinitesimals ∧
      gen ℚ ![] infinitesimals ≠ (0 : K.X 0) ∧
      K.d 1 0 (K.d 2 1 (gen ℚ ![leftHalf, rightHalf] infinitesimals)) = 0 := by
  intro K
  have hJ : infinitesimals ∈ blobLabels ℚ (SingleObj (DualNumber ℚ)) ![leftHalf] :=
    infinitesimals_mem fun i => by fin_cases i; exact infinitesimals_killed (by norm_num)
  have hK : infinitesimals ∈ blobLabels ℚ (SingleObj (DualNumber ℚ)) ![rightHalf] :=
    infinitesimals_mem fun i => by fin_cases i; exact infinitesimals_killed (by norm_num)
  have h0 : gen ℚ ![] infinitesimals ≠ (0 : K.X 0) :=
    gen_ne_zero ℚ ⟨Function.injective_of_subsingleton _, fun i => i.elim0⟩
      (by rw [blobLabels_empty]; trivial) infinitesimals_ne_zero
  have hd2 := blobComplex_d_two ℚ isConfiguration_halves infinitesimals_mem_halves
  refine ⟨fun h => h0 ?_, blobComplex_d_one ℚ hK, h0, ?_⟩
  · have e : gen ℚ ![rightHalf] infinitesimals = gen ℚ ![leftHalf] infinitesimals :=
      sub_eq_zero.1 (hd2.symm.trans h)
    have hne : rightHalf ≠ leftHalf := fun e => by
      have := isConfiguration_halves.1 (a₁ := 0) (a₂ := 1) e.symm
      simp at this
    exact absurd (gen_one_injective ℚ hne hK hJ e) infinitesimals_ne_zero
  · exact congrArg (fun f => f (gen ℚ ![leftHalf, rightHalf] infinitesimals)) (K.d_comp_d 2 1 0)

/-- In a configuration an arc is a twig exactly when no other arc is a strict subset of it. -/
theorem isTwig_iff_not_ssubset {m : ℕ} {B : Fin m → Arc} (hB : IsConfiguration B) (i : Fin m) :
    IsTwig B i ↔ ∀ j, ¬ (B j).toSet ⊂ (B i).toSet :=
  ⟨fun h j hj => hj.ne (by rw [h j hj.subset]),
    fun h j hj => hB.1 (Arc.eq_of_toSet_eq (hj.eq_or_ssubset.resolve_right (h j)))⟩

/-- Were the whole circle (`none`) also a blob, every cycle of positive degree would bound,
whatever the category. -/
theorem wholeCircle_blob_cycle_bounds (m : ℕ) (q : WholeCircle.Chains k C (m + 1))
    (hq : WholeCircle.boundary k C m q = 0) :
    (∀ {j : ℕ} {B : Fin j → Arc}, IsConfiguration B →
        WholeCircle.labels k C j (some ∘ B) = blobLabels k C B) ∧
      ∃ r, WholeCircle.boundary k C (m + 1) r = q :=
  ⟨fun hB => WholeCircle.labels_some hB, WholeCircle.exists_boundary_eq k C m q hq⟩

/-- The diagrams of that larger complex without the whole circle are those of the blob complex. -/
theorem wholeCircle_labels_of_arcs {m : ℕ} {B : Fin m → Arc} (hB : IsConfiguration B) :
    WholeCircle.labels k C m (some ∘ B) = blobLabels k C B :=
  WholeCircle.labels_some hB

open ChainFactorization.CircleBlob in
/-- A blob made of the whole circle cut at `p` has inside it the diagrams of the circle cut at `p`:
their cycles of positive degree bound among them. -/
theorem wholeCircle_cut_cycle_bounds {p : UnitAddCircle} {m : ℕ} {q : Chains k C (m + 1)}
    (hq : q ∈ pointedDiagrams k C p (m + 1)) (hd : boundary k C m q = 0) :
    ∃ r ∈ pointedDiagrams k C p (m + 2), boundary k C (m + 1) r = q :=
  exists_boundary_eq_pointedDiagrams k hq hd

open ChainFactorization.CircleBlob in
/-- In degree zero the labels of such a blob, of vanishing composite over the cut circle, bound
there too. -/
theorem wholeCircle_cut_label_bounds {p : UnitAddCircle} {x : Fields k C}
    (hp : ∀ M : Marking C, x M ≠ 0 → p ∉ M.points)
    (h0 : ∀ J : Arc, p ∉ J.toSet →
      (∀ M : Marking C, x M ≠ 0 → M.Avoids J ∧ ∀ r ∈ M.points, r ∈ J.toSet) →
        evaluateWithin k J x = 0) :
    ∃ r ∈ pointedDiagrams k C p 1, boundary k C 0 r = gen k ![] x :=
  exists_boundary_eq_pointedDiagrams_zero k hp h0

/-! ### Degree one -/

section DegreeOne

open CategoryTheory.Limits CategoryTheory.Hochschild CategoryTheory.HochschildComplexSanity

/-- The form `a ⊗ b ↦ a₀ b₁`, which pairs a value with the infinitesimal part of a derivative. -/
def residue : Hochschild.Chains ℚ (Endo (DualNumber ℚ)) 1 →ₗ[ℚ] ℚ :=
  DirectSum.toModule ℚ _ _ fun _ => PiTensorProduct.lift
    (show MultilinearMap ℚ (fun _ : Fin 2 => DualNumber ℚ) ℚ from
      (MultilinearMap.mkPiAlgebra ℚ (Fin 2) ℚ).compLinearMap
        ![(TrivSqZeroExt.fstHom ℚ ℚ ℚ).toLinearMap, TrivSqZeroExt.sndHom ℚ ℚ])

theorem residue_chain (a b : DualNumber ℚ) :
    residue (chain ℚ ![a, b]) = TrivSqZeroExt.fst a * TrivSqZeroExt.snd b := by
  simp [residue, chain, of, Fin.prod_univ_two]

theorem residue_differential (v : Hochschild.Chains ℚ (Endo (DualNumber ℚ)) 2) :
    residue (differential ℚ (Endo (DualNumber ℚ)) 1 v) = 0 := by
  suffices residue ∘ₗ differential ℚ (Endo (DualNumber ℚ)) 1 = 0 from LinearMap.congr_fun this v
  refine DirectSum.linearMap_ext ℚ fun c => PiTensorProduct.ext (MultilinearMap.ext fun a => ?_)
  obtain rfl : c = HochschildComplexSanity.star 3 := funext fun i => rfl
  show residue (differential ℚ (Endo (DualNumber ℚ)) 1 (chain ℚ a)) = 0
  let b : Fin 3 → DualNumber ℚ := a
  show residue (differential ℚ (Endo (DualNumber ℚ)) 1 (chain ℚ b)) = 0
  rw [show b = ![b 0, b 1, b 2] from funext fun i => by fin_cases i <;> rfl]
  erw [differential_two ℚ (A := DualNumber ℚ)]
  rw [map_add, map_sub, residue_chain, residue_chain, residue_chain]
  simp [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul]
  ring

/-- The first homology of the blob complex of the dual numbers is not zero. -/
theorem blobComplex_homology_one_ne_zero :
    ¬ IsZero ((blobComplex ℚ (Endo (DualNumber ℚ))).homology 1) := fun h => by
  obtain ⟨e₁⟩ := exists_homologyEquiv_bar ℚ (Endo (DualNumber ℚ)) 1
  obtain ⟨e₂⟩ := Blob.CyclicBar.exists_homologyEquiv_hochschildComplex ℚ
    (C := Endo (DualNumber ℚ)) 1
  have h' : IsZero ((Linear.hochschildComplex ℚ (Endo (DualNumber ℚ))).homology 1) :=
    h.of_iso (e₁ ≪≫ₗ e₂).toModuleIso.symm
  let K := Linear.hochschildComplex ℚ (Endo (DualNumber ℚ))
  have hex := (ShortComplex.moduleCat_exact_iff _).1
    ((K.exactAt_iff' 2 1 0 (by simp) (by simp)).1 ((K.exactAt_iff_isZero_homology 1).2 h'))
  obtain ⟨y, hy⟩ := hex (selfCoeff ℚ 1 (chain ℚ ![(1 : DualNumber ℚ), DualNumber.eps])) (by
    show (K.d 1 0).hom _ = 0
    dsimp only [K]
    unfold Linear.hochschildComplex
    rw [hochschildComplex_d]
    show coeffDifferential ℚ _ 0 (selfCoeff ℚ 1 _) = 0
    rw [coeffDifferential_selfCoeff]
    erw [differential_one_comm ℚ (R := DualNumber ℚ), map_zero]
    rfl)
  obtain ⟨z, rfl⟩ := (selfCoeff_bijective (k := ℚ) (C := Endo (DualNumber ℚ)) (m := 2)).2 y
  have hy' : differential ℚ (Endo (DualNumber ℚ)) 1 z =
      chain ℚ ![(1 : DualNumber ℚ), DualNumber.eps] := by
    refine (selfCoeff_bijective (k := ℚ) (C := Endo (DualNumber ℚ)) (m := 1)).1 ?_
    rw [← coeffDifferential_selfCoeff]
    refine Eq.trans ?_ hy
    show _ = (K.d 2 1).hom _
    dsimp only [K]
    unfold Linear.hochschildComplex
    rw [hochschildComplex_d]
    rfl
  have := congrArg residue hy'
  replace this := (residue_differential z).symm.trans (this.trans (residue_chain _ _))
  simp at this

/-- So the hypothesis that no blob is the whole circle is needed: for the dual numbers the cycles
of degree one all bound with that blob admitted, while the blob complex and the Hochschild complex
have homology of degree one that is not zero. -/
theorem wholeCircle_contradicts_hochschild :
    (∀ q : WholeCircle.Chains ℚ (Endo (DualNumber ℚ)) 1,
        WholeCircle.boundary ℚ (Endo (DualNumber ℚ)) 0 q = 0 →
          ∃ r, WholeCircle.boundary ℚ (Endo (DualNumber ℚ)) 1 r = q) ∧
      ¬ IsZero ((blobComplex ℚ (Endo (DualNumber ℚ))).homology 1) ∧
      ¬ IsZero ((Linear.hochschildComplex ℚ (Endo (DualNumber ℚ))).homology 1) := by
  refine ⟨WholeCircle.exists_boundary_eq ℚ _ 0, blobComplex_homology_one_ne_zero, fun h => ?_⟩
  obtain ⟨e₁⟩ := exists_homologyEquiv_bar ℚ (Endo (DualNumber ℚ)) 1
  obtain ⟨e₂⟩ := Blob.CyclicBar.exists_homologyEquiv_hochschildComplex ℚ
    (C := Endo (DualNumber ℚ)) 1
  exact blobComplex_homology_one_ne_zero (h.of_iso (e₁ ≪≫ₗ e₂).toModuleIso)

end DegreeOne

/-- The homology of degree zero with coefficients in an algebra is the algebra modulo its
commutators: for a commutative one the algebra, for the `2 × 2` matrices the field. -/
theorem blobComplex_homology_zero :
    Nonempty ((blobComplex ℚ (HochschildComplexSanity.Endo (DualNumber ℚ))).homology 0 ≃ₗ[ℚ]
      DualNumber ℚ) ∧
    Nonempty ((blobComplex ℚ (HochschildComplexSanity.Endo (Matrix (Fin 2) (Fin 2) ℚ))).homology 0
      ≃ₗ[ℚ] ℚ) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨e₁⟩ := exists_homologyEquiv_bar ℚ (HochschildComplexSanity.Endo (DualNumber ℚ)) 0
    obtain ⟨e₂⟩ := Blob.CyclicBar.exists_homologyEquiv_hochschildComplex ℚ
      (C := HochschildComplexSanity.Endo (DualNumber ℚ)) 0
    obtain ⟨f⟩ := HochschildComplexSanity.nonempty_homology_zero_comm (k := ℚ) (R := DualNumber ℚ)
    exact ⟨e₁ ≪≫ₗ e₂ ≪≫ₗ f⟩
  · obtain ⟨e₁⟩ := exists_homologyEquiv_bar ℚ (HochschildComplexSanity.Endo (Matrix (Fin 2) (Fin 2) ℚ)) 0
    obtain ⟨e₂⟩ := Blob.CyclicBar.exists_homologyEquiv_hochschildComplex ℚ
      (C := HochschildComplexSanity.Endo (Matrix (Fin 2) (Fin 2) ℚ)) 0
    obtain ⟨f⟩ := HochschildComplexSanity.nonempty_homology_zero_matrix
    exact ⟨e₁ ≪≫ₗ e₂ ≪≫ₗ f⟩

/-! ### Configurations of the circle as a manifold -/

section Manifold

open ManifoldSanity ChainFactorization.BlobGluing

theorem add_mem_interior (J : Arc) {t : ℝ} (h₀ : 0 < t) (h₁ : t < J.length) :
    J.start + (t : UnitAddCircle) ∈ interior J.toSet :=
  interior_maximal (image_mono Ioo_subset_Icc_self)
    (((Homeomorph.addLeft J.start).isOpenMap.comp QuotientAddGroup.isOpenMap_coe) _ isOpen_Ioo)
    ⟨t, ⟨h₀, h₁⟩, rfl⟩

theorem isBlobConfiguration_of_isConfiguration {m : ℕ} {B : Fin m → Arc}
    (hB : IsConfiguration B) :
    BlobComplex.IsBlobConfiguration (M := ManifoldSanity.circle) fun i => (B i).toSet := by
  refine ⟨fun i j h => hB.1 (Arc.eq_of_toSet_eq h), ?_⟩
  let rank : Fin m → ℕ := fun k =>
    (Finset.univ.filter fun l => (B l).toSet ⊆ (B k).toSet).card
  let inside : Fin m → UnitAddCircle → Prop := fun k p =>
    0 < offset (B k).start p ∧ offset (B k).start p < (B k).length
  let ends : Finset UnitAddCircle :=
    Finset.univ.image (fun k => (B k).start) ∪ Finset.univ.image fun k => (B k).finish
  let f : ℕ → Finset UnitAddCircle := fun j =>
    ends.filter fun p => ∀ k, rank k ≤ j → ¬inside k p
  have hf : ∀ j, f (j + 1) ⊆ f j := fun j p hp =>
    Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hp).1, fun k hk =>
      (Finset.mem_filter.1 hp).2 k (hk.trans j.le_succ)⟩
  refine ⟨CircleCut.cut (f 0), CircleCut.toCircle m f hf, fun i => ?_⟩
  have hrank : rank i ≤ m := (Finset.card_le_univ _).trans (Fintype.card_fin m).le
  obtain ⟨d₁, d₂, hd, hv⟩ := CircleCut.exists_isStage m f hf (rank i) hrank
  -- an end of the arc is not inside an arc that is glued before
  have hkeep : ∀ τ : ℝ, τ = 0 ∨ τ = (B i).length → ∀ k, rank k ≤ rank i →
      ¬inside k ((B i).start + (τ : UnitAddCircle)) := by
    rintro τ hτ k hk ⟨h₀, h₁⟩
    have hτ0 : 0 ≤ τ := by rcases hτ with rfl | rfl <;> simp [(B i).length_pos.le]
    have hτ1 : τ < 1 := by rcases hτ with rfl | rfl <;> simp [(B i).length_lt_one]
    have hτi : offset (B i).start ((B i).start + (τ : UnitAddCircle)) = τ := offset_add hτ0 hτ1
    have hki : k ≠ i := fun e => by
      subst e
      rw [hτi] at h₀ h₁
      rcases hτ with rfl | rfl <;> linarith
    set o := offset (B k).start ((B i).start + (τ : UnitAddCircle))
    rcases hB.2 k i hki with hdis | hsub | hsub
    · obtain ⟨δ, hδ₀, hδ₁, hδ₂, hδ₃⟩ : ∃ δ : ℝ,
          0 < o + δ ∧ o + δ < (B k).length ∧ 0 < τ + δ ∧ τ + δ < (B i).length := by
        have hL := (B i).length_pos
        rcases hτ with rfl | rfl
        · obtain ⟨δ, hδ, hδ'⟩ := exists_between (lt_min (sub_pos.2 h₁) hL)
          exact ⟨δ, by linarith, by linarith [min_le_left ((B k).length - o) (B i).length],
            by linarith, by linarith [min_le_right ((B k).length - o) (B i).length]⟩
        · obtain ⟨δ, hδ, hδ'⟩ := exists_between (lt_min h₀ hL)
          exact ⟨-δ, by linarith [min_le_left o (B i).length], by linarith,
            by linarith [min_le_right o (B i).length], by linarith⟩
      refine Set.disjoint_left.1 hdis (add_mem_interior (B k) hδ₀ hδ₁) ?_
      rw [show (B k).start + ((o + δ : ℝ) : UnitAddCircle) =
          (B i).start + ((τ + δ : ℝ) : UnitAddCircle) by
        rw [← add_coe_add, ← add_coe_add, add_offset]]
      exact add_mem_interior (B i) hδ₂ hδ₃
    · have h := Arc.offset_add_length_le hsub
      have ha := offset_nonneg (B i).start (B k).start
      have hi₁ := (B i).length_lt_one
      have : τ = offset (B i).start (B k).start + o := by
        refine hτi.symm.trans (offset_eq (by linarith) (by linarith) ?_)
        rw [← add_coe_add, add_offset, add_offset]
      rcases hτ with rfl | rfl <;> linarith
    · refine absurd hk (not_le.2 (Finset.card_lt_card ?_))
      refine Finset.ssubset_iff_subset_ne.2 ⟨fun l hl => ?_, fun e => ?_⟩
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hl).2.trans hsub⟩
      · have : k ∈ Finset.univ.filter fun l => (B l).toSet ⊆ (B i).toSet :=
          e ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, subset_rfl⟩
        exact hki (hB.1 (Arc.eq_of_toSet_eq ((Finset.mem_filter.1 this).2.antisymm hsub)))
  have hstart : (B i).start ∈ f (rank i) :=
    Finset.mem_filter.2 ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)),
      fun k hk => by simpa using hkeep 0 (Or.inl rfl) k hk⟩
  have hfinish : (B i).finish ∈ f (rank i) :=
    Finset.mem_filter.2 ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)),
      hkeep _ (Or.inr rfl)⟩
  have hgap : CircleCut.gap (f (rank i)) (B i).start = (B i).length := by
    refine le_antisymm ?_ (CircleCut.le_gap (B i).length_lt_one.le fun p hp hne => ?_)
    · refine (CircleCut.gap_le_offset hfinish fun e => ?_).trans (B i).offset_finish.le
      have := (B i).offset_finish
      rw [e, offset_self] at this
      exact (B i).length_pos.ne this
    · by_contra hlt
      exact (Finset.mem_filter.1 hp).2 i le_rfl ⟨offset_pos hne, not_le.1 hlt⟩
  obtain ⟨R, e, he⟩ := CircleCut.exists_component (⟨(B i).start, hstart⟩ : ↥(f (rank i)))
  have hpt : ∀ t : unitInterval, d₂.proj (e (Sum.inl t)) =
      (B i).start + (((B i).length * t.1 : ℝ) : UnitAddCircle) := fun t => by
    rw [← hgap]
    exact (hv _).trans (he t)
  have hbd : ∀ t : unitInterval, 0 ≤ (B i).length * t.1 ∧ (B i).length * t.1 ≤ (B i).length :=
    fun t => ⟨mul_nonneg (B i).length_pos.le t.2.1,
      mul_le_of_le_one_right (B i).length_pos.le t.2.2⟩
  refine ⟨_, interval, R, d₁, d₂, e, hd, ?_, fun s t h => ?_, ?_⟩
  · let φ : EuclideanSpace ℝ (Fin 1) ≃ₜ ℝ :=
      ((EuclideanSpace.equiv (Fin 1) ℝ).trans
        (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)).toHomeomorph
    exact ⟨(iccHomeoI (-1 : ℝ) 1 (by norm_num)).symm.trans (φ.subtype fun v => by
      rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs,
        Real.sqrt_sq (abs_nonneg _)]
      exact abs_le).symm⟩
  · have h' := congrArg (offset (B i).start) ((hpt s).symm.trans (h.trans (hpt t)))
    rw [offset_add (hbd s).1 ((hbd s).2.trans_lt (B i).length_lt_one),
      offset_add (hbd t).1 ((hbd t).2.trans_lt (B i).length_lt_one)] at h'
    exact Subtype.ext (mul_left_cancel₀ (B i).length_pos.ne' h')
  · ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨_, hbd t, (hpt t).symm⟩
    · rintro ⟨u, hu, rfl⟩
      refine ⟨(⟨u / (B i).length, div_nonneg hu.1 (B i).length_pos.le,
        (div_le_one (B i).length_pos).2 hu.2⟩ : unitInterval), (hpt _).trans ?_⟩
      rw [mul_div_cancel₀ _ (B i).length_pos.ne']

theorem isConfiguration_of_isBlobConfiguration {m : ℕ} {B : Fin m → Arc}
    (h : BlobComplex.IsBlobConfiguration (M := ManifoldSanity.circle) fun i => (B i).toSet) :
    IsConfiguration B := by
  obtain ⟨hinj, M₀, h, hh⟩ := h
  refine ⟨fun i j e => hinj (congrArg Arc.toSet e), fun i j _ => ?_⟩
  refine or_iff_not_imp_left.2 fun hdis => ?_
  obtain ⟨x, hxi, hxj⟩ := Set.not_disjoint_iff.1 hdis
  obtain ⟨Z, P, R, d₁, d₂, e, hat⟩ := hh i
  obtain ⟨_, _, _, _, _, _, hat'⟩ := hh j
  let V : Set P :=
    (fun p => d₂.proj (e (Sum.inl p))) ⁻¹' (interior (B i).toSet ∩ interior (B j).toSet)
  have hV : IsOpen V := (isOpen_interior.inter isOpen_interior).preimage
    (d₂.proj.continuous.comp (e.continuous.comp continuous_inl))
  have hne : V.Nonempty := by
    obtain ⟨p, hp⟩ := hat.2.2.2.symm.subset (interior_subset hxi)
    refine ⟨p, ?_⟩
    show d₂.proj (e (Sum.inl p)) ∈ interior (B i).toSet ∩ interior (B j).toSet
    rw [show d₂.proj (e (Sum.inl p)) = x from hp]
    exact ⟨hxi, hxj⟩
  by_cases hint : ∃ p ∈ V, p ∉ TopManifold.boundary 1 P
  · obtain ⟨p, hp, hpb⟩ := hint
    exact ConfigurationSanity.subset_or_subset hat hat' hpb (interior_subset hp.2)
  push Not at hint
  exfalso
  have : DiscreteTopology P.boundary := P.boundary.isTopologicalManifold.discreteTopology
  have : Finite P.boundary := finite_of_compact_of_discrete
  have hfin : (TopManifold.boundary 1 P).Finite := Set.finite_coe_iff.1 ‹Finite P.boundary›
  obtain ⟨p, hp⟩ := hne
  have hone : IsOpen ({p} : Set P) := by
    rw [show ({p} : Set P) = V \ (TopManifold.boundary 1 P \ {p}) by
      ext q
      exact ⟨fun e => by rw [e]; exact ⟨hp, fun hn => hn.2 rfl⟩,
        fun hq => by_contra fun hn => hq.2 ⟨hint q hq.1, hn⟩⟩]
    exact hV.sdiff (hfin.sdiff.isClosed)
  have hP := hat.2.1
  have := hP.preconnectedSpace
  have hall := (show IsClopen ({p} : Set P) from ⟨isClosed_singleton, hone⟩).eq_univ ⟨p, rfl⟩
  obtain ⟨φ⟩ := hP
  let o : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := ⟨0, by simp⟩
  let u : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  have hou : o = u := φ.symm.injective ((hall.symm.subset (mem_univ (φ.symm o)) :).trans
    (hall.symm.subset (mem_univ (φ.symm u)) :).symm)
  have := congrArg (fun v : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 =>
    ‖(v : EuclideanSpace ℝ (Fin 1))‖) hou
  simp [o, u] at this

/-- The configurations of arcs are exactly the blob configurations of the circle as a manifold. -/
theorem isConfiguration_iff_isBlobConfiguration {m : ℕ} (B : Fin m → Arc) :
    IsConfiguration B ↔
      BlobComplex.IsBlobConfiguration (M := ManifoldSanity.circle) fun i => (B i).toSet :=
  ⟨isBlobConfiguration_of_isConfiguration, isConfiguration_of_isBlobConfiguration⟩

end Manifold

end BlobComplex.Circle.Sanity

end
