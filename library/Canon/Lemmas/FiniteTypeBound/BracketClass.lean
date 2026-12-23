/-
Primitive unframed chord diagrams from products of brackets of half chords.
-/
import Canon.ChordDiagram.Primitive
import Canon.Lemmas.ChordDiagram.Deframing
import Canon.Lemmas.ChordDiagram.Coproduct
import Canon.Lemmas.ChordDiagram.Degree
import Canon.Lemmas.ChordDiagram.ReducedBialgebra
import Canon.Lemmas.FiniteTypeBound.Bracket

/-!
# Products of brackets of chord ends

The two ends of a chord `c` of a finite set of chords are the pairs `(c, false)` and `(c, true)`. A
word that uses every end once gives, on replacing each end by a name of its chord, a Gauss code,
and a list of bracket trees over the ends gives, on expanding the commutators, a combination of
chord diagrams.

When every tree is a bracket, erasing any chord kills this combination, so the deframing operator
fixes it; when in addition no proper non-empty set of chords is closed under the trees, it is
primitive.
-/

noncomputable section

open scoped TensorProduct

namespace FiniteTypeBound

open ChordDiagram

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The name of a chord in a Gauss code. -/
def chordName (c : κ) : ℕ := (Fintype.equivFin κ c : ℕ)

omit [DecidableEq κ] in
/-- Different chords have different names. -/
theorem chordName_injective : Function.Injective (chordName (κ := κ)) := fun _ _ h =>
  (Fintype.equivFin κ).injective (Fin.ext h)

/-- The list of trees names every end of every chord exactly once. -/
def IsPaired (L : List (FreeMagma (κ × Bool))) : Prop :=
  ∀ x, (allLeaves L).count x = 1

/-- No proper non-empty set of chords is closed under the trees: for each such set some tree has
an end of a chord inside and an end of a chord outside. -/
def IsLinked (L : List (FreeMagma (κ × Bool))) : Prop :=
  ∀ J : Finset κ, J.Nonempty → J ≠ Finset.univ →
    ∃ T ∈ L, (∃ a ∈ leaves T, a.1 ∈ J) ∧ ∃ b ∈ leaves T, b.1 ∉ J

/-- The Gauss code of a word of chord ends. -/
def halfCode (u : List (κ × Bool)) : Fin 1 → List ℕ := fun _ => u.map fun x => chordName x.1

/-- In a word with each end once, the name of each chord stands twice. -/
theorem count_halfCode {u : List (κ × Bool)} (hu : ∀ x, u.count x = 1) (c : κ) :
    (u.map fun x => chordName x.1).count (chordName c) = 2 := by
  have hp : u.Perm (Finset.univ : Finset (κ × Bool)).toList := List.perm_iff_count.mpr fun x => by
    rw [hu, List.count_eq_one_of_mem (Finset.nodup_toList _) (by simp)]
  rw [(hp.map _).count_eq, ← Multiset.coe_count, ← Multiset.map_coe, Finset.coe_toList,
    Multiset.count_map]
  have h2 : ((Finset.univ : Finset (κ × Bool)).filter fun x => chordName c = chordName x.1)
      = {(c, false), (c, true)} := by
    ext ⟨d, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq, chordName_injective.eq_iff, eq_comm (a := c)]
    cases b <;> simp
  rw [← Finset.filter_val, Finset.card_val, h2, Finset.card_pair (by simp)]

/-- A word with each end once gives a Gauss code. -/
theorem isCode_halfCode {u : List (κ × Bool)} (hu : ∀ x, u.count x = 1) :
    IsCode (halfCode u) := by
  refine isCode_one_iff.mpr fun a ha => ?_
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
  exact count_halfCode hu x.1

/-- The names of the chords of such a code are those of all chords. -/
theorem toFinset_halfCode {u : List (κ × Bool)} (hu : ∀ x, u.count x = 1) :
    (u.map fun x => chordName x.1).toFinset = Finset.univ.image (chordName (κ := κ)) := by
  ext a
  simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨x, _, h⟩ => ⟨x.1, h⟩,
    fun ⟨c, h⟩ => ⟨(c, false), List.count_pos_iff.mp (by rw [hu]; exact one_pos), h⟩⟩

/-- The diagram of such a code has as many chords as there are. -/
theorem order_halfCode {u : List (κ × Bool)} (hu : ∀ x, u.count x = 1) :
    (OnCircles.mk (halfCode u) (isCode_halfCode hu)).order = Fintype.card κ := by
  rw [OnCircles.order_mk_eq_card]
  have : flat (halfCode u) = u.map fun x => chordName x.1 := by simp [flat, halfCode]
  rw [this, toFinset_halfCode hu, Finset.card_image_of_injective _ chordName_injective,
    Finset.card_univ]

/-- The linear map that sends a word of chord ends to the class of its code among chord
diagrams. -/
def classMap : WordAlgebra (κ × Bool) →ₗ[ℚ] Space ℚ 1 :=
  (MonoidAlgebra.basis (FreeMonoid (κ × Bool)) ℚ).constr ℚ fun u =>
    Space.ofWords ℚ (halfCode u.toList)

omit [DecidableEq κ] in
/-- The class of a single word. -/
theorem classMap_single (u : FreeMonoid (κ × Bool)) :
    classMap (MonoidAlgebra.single u 1) = Space.ofWords ℚ (halfCode u.toList) := by
  rw [← MonoidAlgebra.basis_apply, classMap, Module.Basis.constr_basis]

/-- The combination of unframed chord diagrams of a list of bracket trees. -/
def bracketClass (L : List (FreeMagma (κ × Bool))) : ReducedSpace ℚ 1 :=
  Space.toReduced ℚ 1 (classMap (slotsPoly L))

omit [Fintype κ] in
/-- A rearrangement of the leaves has each end once. -/
theorem IsPaired.count_eq_one {L : List (FreeMagma (κ × Bool))} (hL : IsPaired L)
    {u : List (κ × Bool)} (hu : u.Perm (allLeaves L)) (x : κ × Bool) : u.count x = 1 := by
  rw [hu.count_eq]
  exact hL x

/-- The class of the product of brackets has as its degree the number of chords. -/
theorem bracketClass_mem_degree {L : List (FreeMagma (κ × Bool))} (hL : IsPaired L) :
    bracketClass L ∈ ReducedSpace.degree ℚ 1 (Fintype.card κ) := by
  have h : ((ReducedSpace.degree ℚ 1 (Fintype.card κ)).mkQ ∘ₗ Space.toReduced ℚ 1 ∘ₗ classMap)
      (slotsPoly L) = (0 : WordAlgebra (κ × Bool) →ₗ[ℚ] _) (slotsPoly L) := by
    refine eq_on_slotsPoly fun u hu => ?_
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, classMap_single,
      Space.ofWords_of_isCode ℚ (isCode_halfCode (hL.count_eq_one hu)), Space.toReduced_of,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    have := ReducedSpace.of_mem_degree ℚ (OnCircles.mk _ (isCode_halfCode (hL.count_eq_one hu)))
    rwa [order_halfCode (hL.count_eq_one hu)] at this
  simpa [bracketClass] using h

/-- The values of the ends that forget the chords whose names are outside `J`. -/
def keepVal (J : Finset ℕ) (a : κ × Bool) : WordAlgebra (κ × Bool) :=
  if chordName a.1 ∈ J then letterVal a else 1

/-- The values of the ends that put the chords with names in `J` into the first and the others
into the second of two words. -/
def splitVal (J : Finset ℕ) (a : κ × Bool) :
    MonoidAlgebra ℚ (FreeMonoid (κ × Bool) × FreeMonoid (κ × Bool)) :=
  MonoidAlgebra.single
    (if chordName a.1 ∈ J then (FreeMonoid.of a, 1) else (1, FreeMonoid.of a)) 1

omit [DecidableEq κ] in
/-- Forgetting the chords outside `J` in a word. -/
theorem prod_map_keepVal (J : Finset ℕ) (u : List (κ × Bool)) :
    (u.map (keepVal J)).prod
      = MonoidAlgebra.single (FreeMonoid.ofList (u.filter fun a => chordName a.1 ∈ J)) 1 := by
  induction u with
  | nil => simp [MonoidAlgebra.one_def]
  | cons a u ih =>
    rw [List.map_cons, List.prod_cons, ih, keepVal]
    by_cases h : chordName a.1 ∈ J
    · simp [h, letterVal, FreeMonoid.ofList_cons]
    · simp [h]

omit [DecidableEq κ] in
/-- Dividing a word by the sets of chords. -/
theorem prod_map_splitVal (J : Finset ℕ) (u : List (κ × Bool)) :
    (u.map (splitVal J)).prod
      = MonoidAlgebra.single (FreeMonoid.ofList (u.filter fun a => chordName a.1 ∈ J),
          FreeMonoid.ofList (u.filter fun a => chordName a.1 ∉ J)) 1 := by
  induction u with
  | nil => simp [MonoidAlgebra.one_def, Prod.one_eq_mk]
  | cons a u ih =>
    rw [List.map_cons, List.prod_cons, ih, splitVal]
    by_cases h : chordName a.1 ∈ J <;> simp [h, FreeMonoid.ofList_cons, Prod.mk_mul_mk]

/-- The map that sends a pair of words to the tensor of their unframed classes. -/
def classPairMap : MonoidAlgebra ℚ (FreeMonoid (κ × Bool) × FreeMonoid (κ × Bool)) →ₗ[ℚ]
    ReducedSpace ℚ 1 ⊗[ℚ] ReducedSpace ℚ 1 :=
  (MonoidAlgebra.basis (FreeMonoid (κ × Bool) × FreeMonoid (κ × Bool)) ℚ).constr ℚ fun u =>
    Space.toReduced ℚ 1 (Space.ofWords ℚ (halfCode u.1.toList))
      ⊗ₜ[ℚ] Space.toReduced ℚ 1 (Space.ofWords ℚ (halfCode u.2.toList))

omit [DecidableEq κ] in
/-- The tensor of the classes of a pair of words. -/
theorem classPairMap_single (u : FreeMonoid (κ × Bool) × FreeMonoid (κ × Bool)) :
    classPairMap (MonoidAlgebra.single u 1)
      = Space.toReduced ℚ 1 (Space.ofWords ℚ (halfCode u.1.toList))
        ⊗ₜ[ℚ] Space.toReduced ℚ 1 (Space.ofWords ℚ (halfCode u.2.toList)) := by
  rw [← MonoidAlgebra.basis_apply, classPairMap, Module.Basis.constr_basis]

/-- Erasing a chord kills a product of brackets. -/
theorem slotsEval_keepVal_eq_zero {L : List (FreeMagma (κ × Bool))} (hL : IsPaired L)
    (hB : ∀ T ∈ L, IsBracket T) {J : Finset ℕ} (hJ : J ⊆ Finset.univ.image (chordName (κ := κ)))
    (hne : J ≠ Finset.univ.image (chordName (κ := κ))) : slotsEval (keepVal (κ := κ) J) L = 0 := by
  obtain ⟨a, ha, haJ⟩ := Finset.exists_of_ssubset (hJ.ssubset_of_ne hne)
  obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp ha
  have hmem : (c, false) ∈ allLeaves L := List.count_pos_iff.mp (by rw [hL]; exact one_pos)
  obtain ⟨l, hl, hcl⟩ := List.mem_flatten.mp hmem
  obtain ⟨T, hT, rfl⟩ := List.mem_map.mp hl
  refine slotsEval_eq_zero _ hT (bracketEval_eq_zero_of_eq_one _ T (hB T hT) ⟨(c, false), hcl, ?_⟩)
  simp [keepVal, haJ]

/-- A product of brackets is fixed by the deframing operator. -/
theorem deframe_classMap_slotsPoly {L : List (FreeMagma (κ × Bool))} (hL : IsPaired L)
    (hB : ∀ T ∈ L, IsBracket T) :
    deframe ℚ 1 (classMap (slotsPoly L)) = classMap (slotsPoly L) := by
  set Θ : Space ℚ 1 := Space.of ℚ (OnCircles.mk ![[0, 0]] (by decide)) with hΘ
  set U : Finset ℕ := Finset.univ.image (chordName (κ := κ)) with hU
  have key : (deframe ℚ 1 ∘ₗ classMap) (slotsPoly L)
      = (∑ J ∈ U.powerset, (LinearMap.mulLeft ℚ ((-Θ) ^ (U.card - J.card))) ∘ₗ classMap
          ∘ₗ (evalWords (keepVal J)).toLinearMap) (slotsPoly L) := by
    refine eq_on_slotsPoly fun u hu => ?_
    have hu' := hL.count_eq_one hu
    rw [LinearMap.comp_apply, classMap_single, Space.ofWords_of_isCode ℚ (isCode_halfCode hu'),
      deframe_of_mk_eq_sum_pow_mul ℚ (isCode_halfCode hu'), LinearMap.sum_apply]
    rw [show halfCode u.toList 0 = u.toList.map (fun x => chordName x.1) from rfl,
      toFinset_halfCode hu', ← hU]
    refine Finset.sum_congr rfl fun J _ => ?_
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, evalWords_single, prod_map_keepVal,
      classMap_single, LinearMap.mulLeft_apply, FreeMonoid.toList_ofList, ← hΘ]
    congr 2
    funext _
    simp [halfCode, List.filter_map, Function.comp_def]
  rw [LinearMap.comp_apply, LinearMap.sum_apply] at key
  rw [key, Finset.sum_eq_single_of_mem U (Finset.mem_powerset_self _)]
  · simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, evalWords_slotsPoly,
      LinearMap.mulLeft_apply, Nat.sub_self, pow_zero, one_mul]
    have hid := eq_on_slotsPoly (L := L)
      (f := classMap ∘ₗ (evalWords (keepVal U)).toLinearMap) (g := classMap) fun u _ => ?_
    · simpa [evalWords_slotsPoly] using hid
    have hall : ∀ a ∈ u.toList, chordName a.1 ∈ U := fun a _ =>
      Finset.mem_image_of_mem _ (Finset.mem_univ _)
    rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, evalWords_single, prod_map_keepVal,
      List.filter_eq_self.mpr fun a ha => decide_eq_true (hall a ha), FreeMonoid.ofList_toList]
  · intro J hJ hne
    simp [evalWords_slotsPoly, slotsEval_keepVal_eq_zero hL hB (Finset.mem_powerset.mp hJ) hne]

/-- The unframed section sends the class of a product of brackets to its framed class. -/
theorem unframedSection_bracketClass {L : List (FreeMagma (κ × Bool))} (hL : IsPaired L)
    (hB : ∀ T ∈ L, IsBracket T) :
    unframedSection ℚ 1 (bracketClass L) = classMap (slotsPoly L) := by
  rw [bracketClass, unframedSection_toReduced, deframe_classMap_slotsPoly hL hB]

/-- The coproduct of the class of a word of chord ends: the sum over the sets of chords of the
tensors of the classes of the two words into which the set divides it. -/
theorem comul_classMap_single {u : FreeMonoid (κ × Bool)} (hu : ∀ x, u.toList.count x = 1) :
    ReducedSpace.comul ℚ 1 (Space.toReduced ℚ 1 (classMap (MonoidAlgebra.single u 1)))
      = ∑ J ∈ (Finset.univ.image (chordName (κ := κ))).powerset,
          classPairMap (evalWords (splitVal J) (MonoidAlgebra.single u 1)) := by
  have h := isCode_halfCode hu
  rw [classMap_single, ReducedSpace.comul_toReduced, Space.ofWords_of_isCode ℚ h,
    ChordDiagram.comul_of, OnCircles.comulSum_mk ℚ h, comulWords, map_sum]
  have hflat : flat (halfCode u.toList) = u.toList.map (fun x => chordName x.1) := by
    simp [flat, halfCode]
  rw [hflat, toFinset_halfCode hu]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [TensorProduct.map_tmul, evalWords_single, prod_map_splitVal, classPairMap_single]
  congr 2 <;> congr 1 <;> funext c
  · simp [ChordDiagram.restrict, halfCode, List.filter_map, Function.comp_def]
  · simp [ChordDiagram.restrict, halfCode, List.filter_map, Function.comp_def]

/-- A product of linked brackets is primitive. -/
theorem bracketClass_mem_primitivePart [Nonempty κ] {L : List (FreeMagma (κ × Bool))}
    (hL : IsPaired L) (hlink : IsLinked L) :
    bracketClass L ∈ ReducedSpace.primitivePart ℚ (Fintype.card κ) := by
  refine ⟨bracketClass_mem_degree hL, ?_⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.sub_apply, sub_sub,
    sub_eq_zero, TensorProduct.mk_apply, LinearMap.flip_apply, TensorProduct.mk_apply]
  set U : Finset ℕ := Finset.univ.image (chordName (κ := κ)) with hU
  have key : (ReducedSpace.comul ℚ 1 ∘ₗ Space.toReduced ℚ 1 ∘ₗ classMap) (slotsPoly L)
      = (∑ J ∈ U.powerset, classPairMap ∘ₗ (evalWords (splitVal J)).toLinearMap) (slotsPoly L) :=
    eq_on_slotsPoly fun u hu => by
      simpa [LinearMap.sum_apply] using comul_classMap_single (hL.count_eq_one hu)
  have hzero : ∀ J ∈ U.powerset, J ≠ ∅ ∧ J ≠ U →
      classPairMap (evalWords (splitVal J) (slotsPoly L)) = 0 := by
    rintro J hJ ⟨h₁, h₂⟩
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr h₁
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_powerset.mp hJ hx)
    have hne : (Finset.univ.filter fun d : κ => chordName d ∈ J) ≠ Finset.univ := fun heq =>
      h₂ (Finset.Subset.antisymm (Finset.mem_powerset.mp hJ) fun y hy => by
        obtain ⟨d, -, rfl⟩ := Finset.mem_image.mp hy
        simpa using Finset.ext_iff.mp heq d)
    obtain ⟨T, hT, ⟨a, haT, ha⟩, b, hbT, hb⟩ := hlink _ ⟨c, by simp [hx]⟩ hne
    have h0 : slotsEval (splitVal (κ := κ) J) L = 0 := by
      refine slotsEval_eq_zero _ hT
        (bracketEval_eq_zero_of_mixed (splitVal J) (fun a => chordName a.1 ∈ J)
          (fun a b ha hb => ?_) T ⟨a, haT, (Finset.mem_filter.mp ha).2⟩
          ⟨b, hbT, fun h => hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩)
      simp [Commute, SemiconjBy, splitVal, ha, hb, Prod.mk_mul_mk]
    simp [evalWords_slotsPoly, h0]
  rw [bracketClass]
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, AlgHom.toLinearMap_apply] at key
  have hne : (∅ : Finset ℕ) ≠ U := (Finset.univ_nonempty.image _).ne_empty.symm
  rw [key, Finset.sum_eq_add_of_mem ∅ U (Finset.empty_mem_powerset _)
    (Finset.mem_powerset_self _) hne hzero, add_comm]
  have hone : Space.toReduced ℚ 1 (Space.ofWords ℚ (halfCode ([] : List (κ × Bool)))) = 1 := by
    rw [Space.ofWords_of_isCode ℚ (w := halfCode ([] : List (κ × Bool))) isCode_empty,
      Space.toReduced_of]
    rfl
  congr 1
  · have h := eq_on_slotsPoly (L := L)
      (f := classPairMap ∘ₗ (evalWords (splitVal U)).toLinearMap)
      (g := ((TensorProduct.mk ℚ (ReducedSpace ℚ 1) (ReducedSpace ℚ 1)).flip 1) ∘ₗ
        Space.toReduced ℚ 1 ∘ₗ classMap) fun u _ => ?_
    · simpa using h
    have hall : ∀ a ∈ u.toList, chordName a.1 ∈ U := fun a _ =>
      Finset.mem_image_of_mem _ (Finset.mem_univ _)
    rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, evalWords_single, prod_map_splitVal,
      List.filter_eq_self.mpr fun a ha => decide_eq_true (hall a ha),
      List.filter_eq_nil_iff.mpr fun a ha => by simpa using hall a ha, classPairMap_single]
    simp [classMap_single, hone]
  · have h := eq_on_slotsPoly (L := L)
      (f := classPairMap ∘ₗ (evalWords (splitVal ∅)).toLinearMap)
      (g := (TensorProduct.mk ℚ (ReducedSpace ℚ 1) (ReducedSpace ℚ 1) 1) ∘ₗ
        Space.toReduced ℚ 1 ∘ₗ classMap) fun u _ => ?_
    · simpa using h
    rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, evalWords_single, prod_map_splitVal,
      classPairMap_single]
    simp [classMap_single, hone]

end FiniteTypeBound

end
