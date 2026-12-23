/-
The columns of a tensor-type complex: one slot varies and the others are fixed.
-/
import Canon.BarNatan.BoundedAboveOperation
import Canon.Lemmas.Homology.SummandPart

/-!
# Columns of the operation on complexes bounded above

Fix a slot `i` of a functor `F` of several slots.  The summands of `boundedAboveOperation F Ω`
are labelled by the summands they choose in the other slots; the part with a given label is, up to
a global sign and a shift of the degree, the image of `Ω i` under the functor `slotFunctor F i W`,
where `W` lists the objects chosen in the other slots.

* `BarNatan.slotFunctor`: the functor of one slot with the other arguments fixed;
* `BarNatan.isFilteredLabel_slotRest`: the labelling filters the total complex;
* `BarNatan.isContractibleOn_slotColumn`: a column is contractible where the image of `Ω i` is;
* `BarNatan.isContractibleOn_boundedAboveOperation` (and its primed form): if all columns are
  contractible, so is the total complex;
* `BarNatan.nonempty_slotColumn_iso`: a column of total degree zero in the other slots, with sign
  `1`, is the image of `Ω i`;
* `BarNatan.exists_slotColumn_shiftIso`: the identification of a column in general.
-/

open CategoryTheory Limits HomologicalComplex

namespace BarNatan

universe v u

variable {ι : Type} [Fintype ι] [LinearOrder ι]
variable {C : ι → Type u} [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)]
variable {C' : Type u} [Category.{v} C'] [Preadditive C']
variable {c : ComplexShape ℤ}

section Slot

/-- The family of morphisms with `f` in the slot `i` and identities in the others. -/
noncomputable def slotUpdateHom (W : ∀ l, C l) (i : ι) {X Y : C i} (f : X ⟶ Y) (l : ι) :
    Function.update W i X l ⟶ Function.update W i Y l :=
  if h : l = i then
    eqToHom (by subst h; simp) ≫ (h.symm ▸ f : (h.symm ▸ X : C l) ⟶ (h.symm ▸ Y : C l)) ≫
      eqToHom (by subst h; simp)
  else eqToHom (by simp [h])

omit [Fintype ι] [∀ i, Preadditive (C i)] in
/-- The component of `slotUpdateHom` in its slot. -/
theorem slotUpdateHom_self (W : ∀ l, C l) (i : ι) {X Y : C i} (f : X ⟶ Y) :
    slotUpdateHom W i f i = eqToHom (by simp) ≫ f ≫ eqToHom (by simp) :=
  dif_pos rfl

omit [Fintype ι] [∀ i, Preadditive (C i)] in
/-- The components of `slotUpdateHom` outside its slot are identities. -/
theorem slotUpdateHom_of_ne (W : ∀ l, C l) (i : ι) {X Y : C i} (f : X ⟶ Y) {l : ι} (h : l ≠ i) :
    slotUpdateHom W i f l = eqToHom (by simp [h]) :=
  dif_neg h

/-- The functor of the slot `i` of `F`, the arguments in the other slots being those of `W`. -/
noncomputable def slotFunctor (F : (∀ i, C i) ⥤ C') (i : ι) (W : ∀ l, C l) : C i ⥤ C' where
  obj X := F.obj (Function.update W i X)
  map f := F.map (slotUpdateHom W i f : Function.update W i _ ⟶ Function.update W i _)
  map_id X := by
    rw [← F.map_id]
    congr 1
    funext l
    by_cases h : l = i
    · subst h
      simp [slotUpdateHom_self]
    · simp [slotUpdateHom_of_ne W i _ h]
  map_comp {X Y Z} f g := by
    rw [← F.map_comp]
    congr 1
    funext l
    by_cases h : l = i
    · subst h
      simp [slotUpdateHom_self]
    · simp [slotUpdateHom_of_ne W i _ h]

omit [Fintype ι] in
/-- The functor of one slot of a functor additive in each slot is additive. -/
theorem IsSlotAdditive.additive_slotFunctor {F : (∀ i, C i) ⥤ C'} (hF : IsSlotAdditive F)
    (i : ι) (W : ∀ l, C l) : (slotFunctor F i W).Additive := by
  refine ⟨fun {X Y f g} => ?_⟩
  have key : ∀ k : X ⟶ Y, (slotUpdateHom W i k : ∀ l, _) = Function.update (slotUpdateHom W i f) i
      (eqToHom (by simp) ≫ k ≫ eqToHom (by simp)) := by
    intro k
    funext l
    by_cases h : l = i
    · subst h
      exact (slotUpdateHom_self W l k).trans (Function.update_self l _ (slotUpdateHom W l f)).symm
    · exact (slotUpdateHom_of_ne W i k h).trans ((slotUpdateHom_of_ne W i f h).symm.trans
        (Function.update_of_ne h _ (slotUpdateHom W i f)).symm)
  change F.map _ = F.map _ + F.map _
  conv_lhs => rw [key]
  rw [Preadditive.add_comp, Preadditive.comp_add,
    hF _ _ (slotUpdateHom W i f) i (eqToHom (by simp) ≫ f ≫ eqToHom (by simp)), ← key, ← key]
  rfl

end Slot

section Shape

/-- A shape whose differentials step by one has them step by the same number `e = ±1`. -/
theorem StepsByOne.exists_sign_rel_iff (hc : StepsByOne c) :
    ∃ e : ℤ, e * e = 1 ∧ ∀ p q, c.Rel p q ↔ q = p + e := by
  rcases hc with rfl | rfl
  · exact ⟨1, rfl, fun p q => eq_comm⟩
  · exact ⟨-1, rfl, fun p q => by simp only [ComplexShape.down_Rel]; omega⟩

/-- Transport of a contraction along isomorphisms that shift the degree and commute with the
differentials up to a sign. -/
theorem _root_.HomologicalComplex.IsContractibleOn.of_shiftIso {V : Type*} [Category V]
    [Preadditive V] {e S : ℤ} (hrel : ∀ p q, c.Rel p q ↔ q = p + e) {P Q : HomologicalComplex V c}
    (θ : ∀ q, Q.X q ≅ P.X (q + S)) {s : ℤ} (hs : s * s = 1)
    (hθ : ∀ p q, (θ p).hom ≫ P.d (p + S) (q + S) = s • (Q.d p q ≫ (θ q).hom)) {U : Set ℤ}
    (hQ : Q.IsContractibleOn {p | p + S ∈ U}) : P.IsContractibleOn U := by
  obtain ⟨h, hh⟩ := hQ
  let h' : ∀ i j, P.X i ⟶ P.X j := fun i j => s •
    ((P.XIsoOfEq (show i = i - S + S by ring)).hom ≫ (θ (i - S)).inv ≫ h (i - S) (j - S) ≫
      (θ (j - S)).hom ≫ (P.XIsoOfEq (show j - S + S = j by ring)).hom)
  have h'_eq : ∀ p q, h' (p + S) (q + S) = s • ((θ p).inv ≫ h p q ≫ (θ q).hom) := by
    intro p q
    have key : ∀ (a b : ℤ) (ha : a = p) (hb : b = q) (e₁ : p + S = a + S) (e₂ : b + S = q + S),
        (P.XIsoOfEq e₁).hom ≫ (θ a).inv ≫ h a b ≫ (θ b).hom ≫ (P.XIsoOfEq e₂).hom =
          (θ p).inv ≫ h p q ≫ (θ q).hom := by
      rintro a b rfl rfl e₁ e₂
      simp
    exact congrArg (s • ·) (key _ _ (by ring) (by ring) _ _)
  refine ⟨h', fun r hr => ?_⟩
  obtain ⟨p, rfl⟩ : ∃ p, r = p + S := ⟨r - S, by ring⟩
  have hn : ∀ t, c.next t = t + e := fun t => c.next_eq' ((hrel _ _).2 rfl)
  have hp : ∀ t, c.prev t = t - e := fun t => c.prev_eq' ((hrel _ _).2 (by ring))
  have k := hh p hr
  have hd : ∀ a b, P.d (a + S) (b + S) = s • ((θ a).inv ≫ Q.d a b ≫ (θ b).hom) := fun a b => by
    rw [← cancel_epi (θ a).hom, hθ a b]
    simp
  rw [nullHomotopicMap_f_apply, hn, hp] at k ⊢
  rw [show p + S + e = p + e + S by ring, show p + S - e = p - e + S by ring, h'_eq, h'_eq, hd,
    hd]
  simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul, hs, one_smul,
    Category.assoc, Iso.hom_inv_id_assoc]
  calc _ = (θ p).inv ≫ (Q.d p (p + e) ≫ h (p + e) p + h p (p - e) ≫ Q.d (p - e) p) ≫ (θ p).hom := by
        simp [Preadditive.add_comp, Preadditive.comp_add]
    _ = 𝟙 _ := by rw [k]; simp

end Shape

section MatIso

variable {A : Type*} [Category A] [Preadditive A] {M N Z : Mat_ A}

/-- The entries of a matrix composed after a reindexing isomorphism. -/
theorem matIsoOfEquiv_hom_comp_apply (φ : M.ι ≃ N.ι) (u : ∀ a, M.X a ≅ N.X (φ a)) (f : N ⟶ Z)
    (a : M.ι) (z : Z.ι) :
    ((matIsoOfEquiv φ u).hom ≫ f) a z = (u a).hom ≫ f (φ a) z := by
  rw [Mat_.comp_apply, Finset.sum_eq_single (φ a)]
  · rw [matIsoOfEquiv_hom_apply]
  · intro m _ hm
    rw [matIsoOfEquiv_hom_apply_of_ne _ _ _ _ (Ne.symm hm), zero_comp]
  · simp

/-- The entries of a matrix composed before a reindexing isomorphism. -/
theorem comp_matIsoOfEquiv_hom_apply (φ : M.ι ≃ N.ι) (u : ∀ a, M.X a ≅ N.X (φ a)) (f : Z ⟶ M)
    (z : Z.ι) (b : M.ι) :
    (f ≫ (matIsoOfEquiv φ u).hom) z (φ b) = f z b ≫ (u b).hom := by
  rw [Mat_.comp_apply, Finset.sum_eq_single b]
  · rw [matIsoOfEquiv_hom_apply]
  · intro m _ hm
    rw [matIsoOfEquiv_hom_apply_of_ne _ _ _ _ fun h => hm (φ.injective h), comp_zero]
  · simp

end MatIso

section Columns

variable (Ω : ∀ i, HomologicalComplex (Mat_ (C i)) c)

/-- The object of a choice of summands. -/
abbrev chosenObj (x : ∀ l, ComplexSummand (Ω l)) : ∀ l, C l :=
  fun l => ((Ω l).X (x l).1).X (x l).2

/-- The summands that a choice makes outside the slot `i`. -/
def slotRest (i : ι) (x : ∀ l, ComplexSummand (Ω l)) :
    ∀ l : {l : ι // l ≠ i}, ComplexSummand (Ω l) :=
  fun l => x l

/-- The sum of the degrees chosen outside the slot `i`. -/
def restDegree (i : ι) (k : ∀ l : {l : ι // l ≠ i}, ComplexSummand (Ω l)) : ℤ :=
  ∑ l, ((k l).1 : ℤ)

/-- The total degree of a choice is the degree in the slot `i` plus the degrees outside it. -/
theorem sum_eq_add_restDegree (i : ι) (x : ∀ l, ComplexSummand (Ω l)) :
    ∑ l, ((x l).1 : ℤ) = (x i).1 + restDegree Ω i (slotRest Ω i x) := by
  rw [restDegree, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  congr 1
  exact Finset.sum_subtype (Finset.univ.erase i) (fun l => by simp) fun l => ((x l).1 : ℤ)

variable {Ω} {F : (∀ i, C i) ⥤ C'}

/-- Between two choices that agree outside the slot `i`, only the differential of that slot
contributes to the entry. -/
theorem aboveEntry_of_slotRest_eq (hF : IsSlotAdditive F) {e : ℤ} (he : e * e = 1)
    (hrel : ∀ p q, c.Rel p q ↔ q = p + e) {i : ι} {x y : ∀ l, ComplexSummand (Ω l)}
    {W : ∀ l, C l} (hxy : slotRest Ω i x = slotRest Ω i y)
    (hx : chosenObj Ω x = Function.update W i (chosenObj Ω x i))
    (hy : chosenObj Ω y = Function.update W i (chosenObj Ω y i)) :
    aboveEntry F Ω x y = operationSign (fun l => ((x l).1 : ℤ)) i •
      (eqToHom (congrArg F.obj hx) ≫ (slotFunctor F i W).map (summandD (Ω i) (x i) (y i)) ≫
        eqToHom (congrArg F.obj hy.symm)) := by
  classical
  have hne : ∀ l (w : ComplexSummand (Ω l)), summandD (Ω l) w w = 0 := fun l w => by
    have h : ¬ c.Rel (w.1 : ℤ) w.1 := fun h => by
      rw [hrel] at h
      have : e = 0 := by omega
      rw [this] at he
      exact zero_ne_one he
    rw [summandD, (Ω l).shape _ _ h]
    rfl
  rw [aboveEntry, Finset.sum_eq_single i]
  · congr 1
    change F.map _ = eqToHom _ ≫ F.map _ ≫ eqToHom _
    rw [← eqToHom_map F hx, ← eqToHom_map F hy.symm, ← F.map_comp, ← F.map_comp]
    congr 1
    funext l
    rw [Pi.comp_apply, Pi.comp_apply]
    by_cases h : l = i
    · subst h
      rw [if_pos rfl, slotUpdateHom_self]
      simp
    · rw [if_neg h, slotUpdateHom_of_ne W i _ h]
      have hl : x l = y l := congrFun hxy ⟨l, h⟩
      simp [summandId, hl]
  · intro j _ hj
    have hzero : ∀ f : ∀ l, chosenObj Ω x l ⟶ chosenObj Ω y l, (∃ l, f l = 0) →
        operationSign (fun l => ((x l).1 : ℤ)) j •
          F.map (f : chosenObj Ω x ⟶ chosenObj Ω y) = 0 := fun f ⟨l, hl⟩ => by
      rw [hF.map_eq_zero f l hl, smul_zero]
    refine hzero _ ?_
    by_cases hi : x i = y i
    · refine ⟨j, ?_⟩
      have hsame : ∀ w w' : ComplexSummand (Ω j), w = w' → summandD (Ω j) w w' = 0 := by
        rintro w _ rfl
        exact hne j w
      exact (if_pos rfl).trans (hsame _ _ (congrFun hxy ⟨j, hj⟩))
    · exact ⟨i, by rw [if_neg hj.symm]; exact dif_neg hi⟩
  · simp

/-- A nonzero entry keeps the choices outside the slot `i` or raises their degrees. -/
theorem slotRest_eq_or_lt (hF : IsSlotAdditive F) {e : ℤ} (he : e * e = 1)
    (hrel : ∀ p q, c.Rel p q ↔ q = p + e) (i : ι) {x y : ∀ l, ComplexSummand (Ω l)}
    (h : aboveEntry F Ω x y ≠ 0) :
    slotRest Ω i x = slotRest Ω i y ∨
      e * restDegree Ω i (slotRest Ω i x) < e * restDegree Ω i (slotRest Ω i y) := by
  classical
  by_cases hxy : slotRest Ω i x = slotRest Ω i y
  · exact Or.inl hxy
  refine Or.inr ?_
  obtain ⟨l, hl⟩ := Function.ne_iff.1 hxy
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hmap := fun (h0 : F.map _ = 0) => hj (by rw [h0, smul_zero])
  have hsame : ∀ m, m ≠ j → x m = y m := fun m hm => by
    by_contra hne
    exact hmap (hF.map_eq_zero _ m (by rw [if_neg hm]; exact dif_neg hne))
  have hlj : (l : ι) = j := by_contra fun hne => hl (hsame _ hne)
  have hi : x i = y i := hsame i (hlj ▸ Ne.symm l.2)
  have hsum := aboveEntry_ne_zero hF (fun p q => (hrel p q).1) h
  rw [sum_eq_add_restDegree Ω i, sum_eq_add_restDegree Ω i, hi] at hsum
  have : restDegree Ω i (slotRest Ω i y) = restDegree Ω i (slotRest Ω i x) + e := by omega
  rw [this, mul_add, he]
  omega

variable {hΩ : ∀ i, boundedAbove (Ω i)}

/-- The labelling of the summands of the total complex by their choices outside the slot `i`. -/
def slotLabel (hF : IsSlotAdditive F) (hc : StepsByOne c) (hΩ : ∀ i, boundedAbove (Ω i)) (i : ι)
    (r : ℤ) (x : ((boundedAboveOperation F hF hc Ω hΩ).X r).ι) :
    ∀ l : {l : ι // l ≠ i}, ComplexSummand (Ω l) :=
  slotRest Ω i (Subtype.val (p := fun x => ∑ l, ((x l).1 : ℤ) = r) x)

/-- An entry of the total complex is an entry between choices, or zero. -/
theorem boundedAboveOperation_d_apply (hF : IsSlotAdditive F) (hc : StepsByOne c) {r s : ℤ}
    (h : c.Rel r s) (x : AboveIndex Ω r) (y : AboveIndex Ω s) :
    (boundedAboveOperation F hF hc Ω hΩ).d r s x y = aboveEntry F Ω x.1 y.1 := by
  classical
  have e : (boundedAboveOperation F hF hc Ω hΩ).d r s = aboveD F Ω hΩ r s := if_pos h
  rw [e]
  rfl

/-- The labelling by the choices outside one slot filters the total complex, the level being the
degree outside the slot, counted in the direction of the differential. -/
theorem isFilteredLabel_slotRest (hF : IsSlotAdditive F) (hc : StepsByOne c) (i : ι) {e : ℤ}
    (he : e * e = 1) (hrel : ∀ p q, c.Rel p q ↔ q = p + e) :
    (boundedAboveOperation F hF hc Ω hΩ).IsFilteredLabel (slotLabel (Ω := Ω) hF hc hΩ i)
      (fun k => e * restDegree Ω i k) := by
  intro r s x y h
  by_cases hrs : c.Rel r s
  · exact slotRest_eq_or_lt hF he hrel i fun h0 =>
      h ((boundedAboveOperation_d_apply hF hc hrs x y).trans h0)
  · refine absurd ?_ h
    rw [(boundedAboveOperation F hF hc Ω hΩ).shape r s hrs]
    rfl

/-- The sign of a slot depends on the choices in the slots before it only. -/
theorem operationSign_congr {i : ι} {x y : ∀ l, ComplexSummand (Ω l)}
    (h : slotRest Ω i x = slotRest Ω i y) :
    operationSign (fun l => ((x l).1 : ℤ)) i = operationSign (fun l => ((y l).1 : ℤ)) i := by
  unfold operationSign
  refine congrArg (fun t : ℤ => (-1 : ℤ) ^ t.natAbs) (Finset.sum_congr rfl fun l hl => ?_)
  exact congrArg (fun w : ComplexSummand (Ω l) => (w.1 : ℤ))
    (congrFun h ⟨l, ne_of_lt (Finset.mem_filter.1 hl).2⟩)

omit [Fintype ι] in
/-- The objects of a choice changed in the slot `i`. -/
theorem chosenObj_update (x : ∀ l, ComplexSummand (Ω l)) (i : ι) (w : ComplexSummand (Ω i)) :
    chosenObj Ω (Function.update x i w) =
      Function.update (chosenObj Ω x) i (((Ω i).X w.1).X w.2) := by
  funext l
  by_cases hl : l = i
  · subst hl
    rw [Function.update_self]
    exact congrArg (fun v : ComplexSummand (Ω l) => ((Ω l).X v.1).X v.2)
      (Function.update_self l w x)
  · rw [Function.update_of_ne hl]
    exact congrArg (fun v : ComplexSummand (Ω l) => ((Ω l).X v.1).X v.2)
      (Function.update_of_ne hl w x)

omit [Fintype ι] in
/-- Changing a choice in the slot `i` does not change it outside. -/
theorem slotRest_update (x : ∀ l, ComplexSummand (Ω l)) (i : ι) (w : ComplexSummand (Ω i)) :
    slotRest Ω i (Function.update x i w) = slotRest Ω i x :=
  funext fun l => show Function.update x i w (l : ι) = x l from Function.update_of_ne l.2 w x

/-- Between two choices that differ from a given one at most in the slot `i`, the entry is the
differential of that slot under the slot functor, with the sign of the slot. -/
theorem aboveEntry_update (hF : IsSlotAdditive F) {e : ℤ} (he : e * e = 1)
    (hrel : ∀ p q, c.Rel p q ↔ q = p + e) (x : ∀ l, ComplexSummand (Ω l)) (i : ι)
    (w w' : ComplexSummand (Ω i)) :
    aboveEntry F Ω (Function.update x i w) (Function.update x i w') =
      operationSign (fun l => ((x l).1 : ℤ)) i •
        (eqToHom (congrArg F.obj (chosenObj_update x i w)) ≫
          (slotFunctor F i (chosenObj Ω x)).map (summandD (Ω i) w w') ≫
            eqToHom (congrArg F.obj (chosenObj_update x i w').symm)) := by
  have key : ∀ (a b : ∀ l, ComplexSummand (Ω l)) (u v : ComplexSummand (Ω i)),
      slotRest Ω i a = slotRest Ω i b → a i = u → b i = v →
      ∀ (ha : chosenObj Ω a = Function.update (chosenObj Ω x) i (((Ω i).X u.1).X u.2))
        (hb : chosenObj Ω b = Function.update (chosenObj Ω x) i (((Ω i).X v.1).X v.2)),
      aboveEntry F Ω a b = operationSign (fun l => ((a l).1 : ℤ)) i •
        (eqToHom (congrArg F.obj ha) ≫
          (slotFunctor F i (chosenObj Ω x)).map (summandD (Ω i) u v) ≫
            eqToHom (congrArg F.obj hb.symm)) := by
    intro a b u v hab hu hv ha hb
    subst hu hv
    exact aboveEntry_of_slotRest_eq hF he hrel hab ha hb
  rw [key _ _ w w' ((slotRest_update x i w).trans (slotRest_update x i w').symm)
    (Function.update_self i w x) (Function.update_self i w' x) (chosenObj_update x i w)
    (chosenObj_update x i w'), operationSign_congr (slotRest_update x i w)]

/-- The column of the choice `x` is the image of `Ω i` under the slot functor, with the degrees
shifted by the degree of the other slots and the differentials multiplied by the sign of the
slot. -/
theorem exists_slotColumn_shiftIso (hF : IsSlotAdditive F) (hc : StepsByOne c) (i : ι) {e : ℤ}
    (he : e * e = 1) (hrel : ∀ p q, c.Rel p q ↔ q = p + e) (x : ∀ l, ComplexSummand (Ω l)) :
    haveI := hF.additive_slotFunctor i (chosenObj Ω x)
    ∃ θ : ∀ q, ((((slotFunctor F i (chosenObj Ω x)).mapMat_.mapHomologicalComplex c).obj
        (Ω i)).X q) ≅ ((boundedAboveOperation F hF hc Ω hΩ).summandPart
          (slotLabel (Ω := Ω) hF hc hΩ i) _ (isFilteredLabel_slotRest hF hc i he hrel)
          (slotRest Ω i x)).X (q + restDegree Ω i (slotRest Ω i x)),
      ∀ p q, (θ p).hom ≫ ((boundedAboveOperation F hF hc Ω hΩ).summandPart
          (slotLabel (Ω := Ω) hF hc hΩ i) _ (isFilteredLabel_slotRest hF hc i he hrel)
          (slotRest Ω i x)).d (p + restDegree Ω i (slotRest Ω i x))
            (q + restDegree Ω i (slotRest Ω i x)) =
        operationSign (fun l => ((x l).1 : ℤ)) i •
          ((((slotFunctor F i (chosenObj Ω x)).mapMat_.mapHomologicalComplex c).obj
            (Ω i)).d p q ≫ (θ q).hom) := by
  classical
  have := hF.additive_slotFunctor i (chosenObj Ω x)
  set G := slotFunctor F i (chosenObj Ω x)
  set S := restDegree Ω i (slotRest Ω i x)
  set P := (boundedAboveOperation F hF hc Ω hΩ).summandPart
    (slotLabel (Ω := Ω) hF hc hΩ i) _ (isFilteredLabel_slotRest hF hc i he hrel) (slotRest Ω i x)
  have hsum : ∀ w : ComplexSummand (Ω i),
      ∑ l, ((Function.update x i w l).1 : ℤ) = w.1 + S := fun w => by
    rw [sum_eq_add_restDegree Ω i, slotRest_update, Function.update_self]
  have hdeg : ∀ q (m : (P.X (q + S)).ι), ((m.1.1 i).1 : ℤ) = q := fun q m => by
    have h1 : q + S = ((m.1.1 i).1 : ℤ) + S := (m.1.2).symm.trans
      ((sum_eq_add_restDegree Ω i m.1.1).trans
        (congrArg (fun z => ((m.1.1 i).1 : ℤ) + restDegree Ω i z) m.2))
    omega
  let emb : ∀ q, ¬ IsZero ((Ω i).X q) → ((Ω i).X q).ι → (P.X (q + S)).ι := fun q hq b =>
    ⟨⟨Function.update x i ⟨⟨q, hq⟩, b⟩, hsum _⟩, slotRest_update x i _⟩
  have hemb : ∀ q hq, Function.Bijective (emb q hq) := fun q hq => by
    constructor
    · intro b₁ b₂ hb
      have h1 : (⟨⟨q, hq⟩, b₁⟩ : ComplexSummand (Ω i)) = ⟨⟨q, hq⟩, b₂⟩ :=
        (Function.update_self i (⟨⟨q, hq⟩, b₁⟩ : ComplexSummand (Ω i)) x).symm.trans
          ((congrArg (fun z : (P.X (q + S)).ι => z.1.1 i) hb).trans
            (Function.update_self i (⟨⟨q, hq⟩, b₂⟩ : ComplexSummand (Ω i)) x))
      exact eq_of_heq (Sigma.mk.inj h1).2
    · intro m
      rcases hm : m.1.1 i with ⟨⟨q', hq'⟩, b⟩
      obtain rfl : q' = q :=
        (congrArg (fun v : ComplexSummand (Ω i) => (v.1 : ℤ)) hm).symm.trans (hdeg q m)
      refine ⟨b, Subtype.ext (Subtype.ext (funext fun l => ?_))⟩
      by_cases hl : l = i
      · subst hl
        exact (Function.update_self l _ x).trans hm.symm
      · exact (Function.update_of_ne hl _ x).trans (congrFun m.2 ⟨l, hl⟩).symm
  let u : ∀ q hq b, G.obj (((Ω i).X q).X b) ≅ (P.X (q + S)).X (emb q hq b) := fun q hq b =>
    eqToIso (congrArg F.obj (chosenObj_update x i ⟨⟨q, hq⟩, b⟩)).symm
  let θ : ∀ q, (((G.mapMat_.mapHomologicalComplex c).obj (Ω i)).X q) ≅ P.X (q + S) := fun q =>
    if hq : IsZero ((Ω i).X q) then
      (G.mapMat_.map_isZero hq).iso (by
        have : IsEmpty (P.X (q + S)).ι := ⟨fun m => (m.1.1 i).1.2 (by rw [hdeg q m]; exact hq)⟩
        exact isZero_of_isEmpty _)
    else matIsoOfEquiv (Equiv.ofBijective _ (hemb q hq)) (u q hq)
  refine ⟨θ, fun p q => ?_⟩
  by_cases hp : IsZero ((Ω i).X p)
  · exact (G.mapMat_.map_isZero hp).eq_of_src _ _
  by_cases hq : IsZero ((Ω i).X q)
  · exact ((G.mapMat_.map_isZero hq).of_iso (θ q).symm).eq_of_tgt _ _
  have ep : θ p = matIsoOfEquiv (Equiv.ofBijective _ (hemb p hp)) (u p hp) := dif_neg hp
  have eq : θ q = matIsoOfEquiv (Equiv.ofBijective _ (hemb q hq)) (u q hq) := dif_neg hq
  rw [ep, eq]
  ext a m
  obtain ⟨b, rfl⟩ := (hemb q hq).surjective m
  have hl := matIsoOfEquiv_hom_comp_apply (Equiv.ofBijective _ (hemb p hp)) (u p hp)
    (P.d (p + S) (q + S)) a (emb q hq b)
  have hr := comp_matIsoOfEquiv_hom_apply (Equiv.ofBijective _ (hemb q hq)) (u q hq)
    (((G.mapMat_.mapHomologicalComplex c).obj (Ω i)).d p q) a b
  refine hl.trans (Eq.trans ?_ (congrArg (operationSign _ i • ·) hr).symm)
  by_cases hpq : c.Rel p q
  · have hpq' : c.Rel (p + S) (q + S) := by
      rw [hrel] at hpq ⊢
      omega
    refine (congrArg ((u p hp a).hom ≫ ·) ((boundedAboveOperation_d_apply hF hc hpq'
      (emb p hp a).1 (emb q hq b).1).trans
        (aboveEntry_update hF he hrel x i ⟨⟨p, hp⟩, a⟩ ⟨⟨q, hq⟩, b⟩))).trans ?_
    have conj : ∀ {A B D E : C'} (h : A = B) (k : D = E) (f : A ⟶ D) (n : ℤ),
        (eqToIso h).hom ≫ (n • (eqToHom h.symm ≫ f ≫ eqToHom k)) =
          n • (f ≫ (eqToIso k).hom) := by
      intro A B D E h k f n
      subst h k
      simp
    exact conj _ _ _ _
  · have hpq' : ¬ c.Rel (p + S) (q + S) := by
      rw [hrel] at hpq ⊢
      omega
    refine (congrArg (fun f : P.X (p + S) ⟶ P.X (q + S) => (u p hp a).hom ≫ f _ _)
      (P.shape _ _ hpq')).trans (comp_zero.trans ?_)
    refine Eq.symm ((congrArg (fun f => operationSign _ i • (f ≫ (u q hq b).hom)) ?_).trans
      ((congrArg (operationSign _ i • ·) zero_comp).trans (smul_zero _)))
    change G.map ((Ω i).d p q a b) = 0
    rw [(Ω i).shape _ _ hpq]
    exact G.map_zero _ _

/-- A column is contractible in the degrees of `U` when the image of `Ω i` under the slot functor
is contractible in the degrees that the column sends into `U`. -/
theorem isContractibleOn_slotColumn (hF : IsSlotAdditive F) (hc : StepsByOne c) (i : ι) {e : ℤ}
    (he : e * e = 1) (hrel : ∀ p q, c.Rel p q ↔ q = p + e) {U : Set ℤ}
    (k : ∀ l : {l : ι // l ≠ i}, ComplexSummand (Ω l))
    (h : ∀ x : ∀ l, ComplexSummand (Ω l), slotRest Ω i x = k →
      haveI := hF.additive_slotFunctor i (chosenObj Ω x)
      (((slotFunctor F i (chosenObj Ω x)).mapMat_.mapHomologicalComplex c).obj
        (Ω i)).IsContractibleOn {p | p + restDegree Ω i k ∈ U}) :
    ((boundedAboveOperation F hF hc Ω hΩ).summandPart (slotLabel (Ω := Ω) hF hc hΩ i) _
      (isFilteredLabel_slotRest hF hc i he hrel) k).IsContractibleOn U := by
  classical
  by_cases hne : ∃ x : ∀ l, ComplexSummand (Ω l), slotRest Ω i x = k
  · obtain ⟨x, rfl⟩ := hne
    have := hF.additive_slotFunctor i (chosenObj Ω x)
    obtain ⟨θ, hθ⟩ := exists_slotColumn_shiftIso (hΩ := hΩ) hF hc i he hrel x
    refine IsContractibleOn.of_shiftIso hrel θ (s := operationSign _ i) ?_ hθ (h x rfl)
    simp only [operationSign, ← pow_add]
    exact Even.neg_one_pow (Even.add_self _)
  · refine IsContractibleOn.of_isZero fun r _ => ?_
    have : IsEmpty (((boundedAboveOperation F hF hc Ω hΩ).summandPart (slotLabel (Ω := Ω)
        hF hc hΩ i) _ (isFilteredLabel_slotRest hF hc i he hrel) k).X r).ι :=
      ⟨fun m => hne ⟨m.1.1, m.2⟩⟩
    exact isZero_of_isEmpty _

/-- A column of degree zero outside the slot `i` with sign `1` is isomorphic to the image of
`Ω i`. -/
theorem nonempty_slotColumn_iso (hF : IsSlotAdditive F) (hc : StepsByOne c) (i : ι) {e : ℤ}
    (he : e * e = 1) (hrel : ∀ p q, c.Rel p q ↔ q = p + e) (x : ∀ l, ComplexSummand (Ω l))
    (hx : ∀ l, l ≠ i → ((x l).1 : ℤ) = 0) :
    haveI := hF.additive_slotFunctor i (chosenObj Ω x)
    Nonempty ((boundedAboveOperation F hF hc Ω hΩ).summandPart (slotLabel (Ω := Ω) hF hc hΩ i) _
      (isFilteredLabel_slotRest hF hc i he hrel) (slotRest Ω i x) ≅
      ((slotFunctor F i (chosenObj Ω x)).mapMat_.mapHomologicalComplex c).obj (Ω i)) := by
  have := hF.additive_slotFunctor i (chosenObj Ω x)
  obtain ⟨θ, hθ⟩ := exists_slotColumn_shiftIso (hΩ := hΩ) hF hc i he hrel x
  have hS : restDegree Ω i (slotRest Ω i x) = 0 := Finset.sum_eq_zero fun l _ => hx l l.2
  have hsign : operationSign (fun l => ((x l).1 : ℤ)) i = 1 := by
    unfold operationSign
    rw [Finset.sum_eq_zero fun l hl => hx l (ne_of_lt (Finset.mem_filter.1 hl).2)]
    rfl
  refine ⟨(Hom.isoOfComponents (fun q => θ q ≪≫
    HomologicalComplex.XIsoOfEq _ (by rw [hS, add_zero])) fun p q _ => ?_).symm⟩
  have h := hθ p q
  rw [hsign, one_smul] at h
  simp only [Iso.trans_hom, Category.assoc]
  rw [← reassoc_of% h]
  simp

/-- If every column is contractible in the degrees of a set closed under successors, so is the
total complex. -/
theorem isContractibleOn_boundedAboveOperation (hF : IsSlotAdditive F) (hc : StepsByOne c)
    (i : ι) {U : Set ℤ} (hU : ∀ p q, c.Rel p q → p ∈ U → q ∈ U)
    (h : ∀ x : ∀ l, ComplexSummand (Ω l),
      haveI := hF.additive_slotFunctor i (chosenObj Ω x)
      (((slotFunctor F i (chosenObj Ω x)).mapMat_.mapHomologicalComplex c).obj
        (Ω i)).IsContractibleOn {p | p + restDegree Ω i (slotRest Ω i x) ∈ U}) :
    (boundedAboveOperation F hF hc Ω hΩ).IsContractibleOn U := by
  obtain ⟨e, he, hrel⟩ := hc.exists_sign_rel_iff
  exact isContractibleOn_of_summandPart (isFilteredLabel_slotRest hF hc i he hrel) hU fun k =>
    isContractibleOn_slotColumn hF hc i he hrel k fun x hx => hx ▸ h x

end Columns

end BarNatan
