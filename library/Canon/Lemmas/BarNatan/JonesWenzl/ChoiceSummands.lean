/-
The summands of a tensor-type complex that come from chosen objects in every slot.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.AboveFunctoriality

/-!
# Summands of the operation on complexes bounded above

Maps from an object in every slot to the chain objects of the complexes there, each map
concentrated in one degree, give a map from the value of the functor at these objects to the
chain object of the total complex in the sum of the degrees, and dually.

* `BarNatan.choiceIn`, `BarNatan.choiceOut`: these maps.
* `BarNatan.choiceIn_comp_choiceOut`, `BarNatan.choiceIn_comp_aboveD`: their composites, and the
  differential on such a summand.
* `BarNatan.choiceOut_comp_choiceIn`: isomorphisms in every slot give the projection to one
  multidegree.
-/

open CategoryTheory

noncomputable section

namespace BarNatan

universe v v' u u'

/-- The column of a matrix at a summand of its target. -/
def matCol {A : Type u} [Category.{v} A] [Preadditive A] {M N : Mat_ A} (f : M ⟶ N) (b : N.ι) :
    M ⟶ (Mat_.embedding A).obj (N.X b) :=
  fun w _ => f w b

/-- A composite with a column is the entry of the composite. -/
theorem comp_matCol {A : Type u} [Category.{v} A] [Preadditive A] {L M N : Mat_ A} (g : L ⟶ M)
    (f : M ⟶ N) (b : N.ι) (a : L.ι) : (g ≫ matCol f b) a PUnit.unit = (g ≫ f) a b :=
  (Mat_.comp_apply g (matCol f b) a PUnit.unit).trans (Mat_.comp_apply g f a b).symm

variable {ι : Type} [Fintype ι] [LinearOrder ι]
variable {C : ι → Type u} [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)]
variable {C' : Type u'} [Category.{v'} C'] [Preadditive C']
variable {c : ComplexShape ℤ} {F : (∀ i, C i) ⥤ C'}
variable {Ω : ∀ i, HomologicalComplex (Mat_ (C i)) c} {hΩ : ∀ i, boundedAbove (Ω i)}
variable {W W' : ∀ i, C i} {a : ι → ℤ}

variable (F hΩ) in
/-- Maps into the complexes, one from an object in every slot, as a map into a chain object of
the operation. -/
def choiceIn (u : ∀ i p, (Mat_.embedding (C i)).obj (W i) ⟶ (Ω i).X p) (r : ℤ) :
    (Mat_.embedding C').obj (F.obj W) ⟶ aboveObj F Ω hΩ r :=
  fun _ x => F.map ((fun i => u i (x.1 i).1 PUnit.unit (x.1 i).2 :
    ∀ i, W i ⟶ ((Ω i).X (x.1 i).1).X (x.1 i).2) : W ⟶ fun i => ((Ω i).X (x.1 i).1).X (x.1 i).2)

variable (F hΩ) in
/-- Maps out of the complexes, one to an object in every slot, as a map out of a chain object of
the operation. -/
def choiceOut (v : ∀ i p, (Ω i).X p ⟶ (Mat_.embedding (C i)).obj (W i)) (r : ℤ) :
    aboveObj F Ω hΩ r ⟶ (Mat_.embedding C').obj (F.obj W) :=
  fun x _ => F.map ((fun i => v i (x.1 i).1 (x.1 i).2 PUnit.unit :
    ∀ i, ((Ω i).X (x.1 i).1).X (x.1 i).2 ⟶ W i) : (fun i => ((Ω i).X (x.1 i).1).X (x.1 i).2) ⟶ W)

variable (F) in
/-- The value of the functor at the composites through the degrees `a`. -/
def choiceValue (u : ∀ i p, (Mat_.embedding (C i)).obj (W i) ⟶ (Ω i).X p) (a : ι → ℤ)
    (v : ∀ i p, (Ω i).X p ⟶ (Mat_.embedding (C i)).obj (W' i)) : F.obj W ⟶ F.obj W' :=
  F.map ((fun i => (u i (a i) ≫ v i (a i)) PUnit.unit PUnit.unit : ∀ i, W i ⟶ W' i) : W ⟶ W')

/-- A sum over the choices of summands of a total degree of composites through a map concentrated
in one multidegree is the value at the composites in that multidegree. -/
theorem sum_choice_comp (hF : IsSlotAdditive F)
    {u : ∀ i p, (Mat_.embedding (C i)).obj (W i) ⟶ (Ω i).X p}
    (hu : ∀ i p, p ≠ a i → u i p = 0) {r : ℤ} (hr : ∑ i, a i = r) (σ : (ι → ℤ) → ℤ)
    (v : ∀ i p, (Ω i).X p ⟶ (Mat_.embedding (C i)).obj (W' i)) [Fintype (AboveIndex Ω r)] :
    ∑ x : AboveIndex Ω r,
        F.map ((fun i => u i (x.1 i).1 PUnit.unit (x.1 i).2 :
            ∀ i, W i ⟶ ((Ω i).X (x.1 i).1).X (x.1 i).2) :
          W ⟶ fun i => ((Ω i).X (x.1 i).1).X (x.1 i).2) ≫
        (σ (fun i => ((x.1 i).1 : ℤ)) •
          F.map ((fun i => v i (x.1 i).1 (x.1 i).2 PUnit.unit :
              ∀ i, ((Ω i).X (x.1 i).1).X (x.1 i).2 ⟶ W' i) :
            (fun i => ((Ω i).X (x.1 i).1).X (x.1 i).2) ⟶ W')) =
      σ a • choiceValue F u a v := by
  classical
  have hcomp : choiceValue F u a v = ∑ w : ∀ i, ((Ω i).X (a i)).ι,
      F.map ((fun i => u i (a i) PUnit.unit (w i) : ∀ i, W i ⟶ ((Ω i).X (a i)).X (w i)) :
        W ⟶ fun i => ((Ω i).X (a i)).X (w i)) ≫
      F.map ((fun i => v i (a i) (w i) PUnit.unit : ∀ i, ((Ω i).X (a i)).X (w i) ⟶ W' i) :
        (fun i => ((Ω i).X (a i)).X (w i)) ⟶ W') := by
    simp only [← F.map_comp]
    refine (congrArg F.map (funext fun i => ?_)).trans
      (hF.map_sum fun i (w : ((Ω i).X (a i)).ι) => u i (a i) PUnit.unit w ≫ v i (a i) w PUnit.unit)
    exact Mat_.comp_apply _ _ _ _
  have hdeg : ∀ x : AboveIndex Ω r,
      F.map ((fun i => u i (x.1 i).1 PUnit.unit (x.1 i).2 :
          ∀ i, W i ⟶ ((Ω i).X (x.1 i).1).X (x.1 i).2) :
        W ⟶ fun i => ((Ω i).X (x.1 i).1).X (x.1 i).2) ≠ 0 →
      (fun i => ((x.1 i).1 : ℤ)) = a := fun x hx => funext fun i => by
    by_contra h
    exact hx (hF.map_eq_zero _ i (congrFun (congrFun (hu i _ h) PUnit.unit) (x.1 i).2))
  refine Eq.trans ?_ ((congrArg (σ a • ·) hcomp).trans Finset.smul_sum).symm
  refine Finset.sum_bij_ne_zero (fun x _ hx i =>
    cast (congrArg (fun p => ((Ω i).X p).ι) (congrFun (hdeg x fun h => hx (by
      rw [h, Limits.zero_comp])) i)) (x.1 i).2) (fun _ _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro x₁ _ h₁ x₂ _ h₂ h
    have d₁ := hdeg x₁ fun h' => h₁ (by rw [h', Limits.zero_comp])
    have d₂ := hdeg x₂ fun h' => h₂ (by rw [h', Limits.zero_comp])
    refine Subtype.ext (funext fun i => ?_)
    have hi := congrFun h i
    have e₁ : (x₁.1 i).1 = (x₂.1 i).1 :=
      Subtype.ext ((congrFun d₁ i).trans (congrFun d₂ i).symm)
    exact Sigma.ext e₁ (((cast_heq _ _).symm.trans (heq_of_eq hi)).trans (cast_heq _ _))
  · intro w _ hw
    have hne : ∀ i, ¬ Limits.IsZero ((Ω i).X (a i)) := fun i h => hw
      (((congrArg (fun f => σ a • (f ≫ _)) (hF.map_eq_zero _ i (congrFun (congrFun
          (h.eq_of_tgt (u i (a i)) 0) PUnit.unit) (w i)))).trans
        (congrArg (σ a • ·) Limits.zero_comp)).trans (smul_zero _))
    refine ⟨⟨fun i => ⟨⟨a i, hne i⟩, w i⟩, hr⟩, Finset.mem_univ _, ?_,
      funext fun i => eq_of_heq (cast_heq _ _)⟩
    intro h0
    exact hw ((Preadditive.comp_zsmul _ _ _).symm.trans h0)
  · intro x _ hx
    have d := hdeg x fun h' => hx (by rw [h', Limits.zero_comp])
    obtain ⟨x, hxr⟩ := x
    obtain ⟨p, w, rfl⟩ : ∃ (p : ∀ i, {p : ℤ // ¬ Limits.IsZero ((Ω i).X p)})
        (w : ∀ i, ((Ω i).X (p i)).ι), x = fun i => ⟨p i, w i⟩ :=
      ⟨fun i => (x i).1, fun i => (x i).2, rfl⟩
    obtain rfl : (fun i => (p i : ℤ)) = a := d
    exact Preadditive.comp_zsmul _ _ _

/-- **A summand followed by a projection.** -/
theorem choiceIn_comp_choiceOut (hF : IsSlotAdditive F)
    {u : ∀ i p, (Mat_.embedding (C i)).obj (W i) ⟶ (Ω i).X p}
    (hu : ∀ i p, p ≠ a i → u i p = 0) {r : ℤ} (hr : ∑ i, a i = r)
    (v : ∀ i p, (Ω i).X p ⟶ (Mat_.embedding (C i)).obj (W' i)) :
    choiceIn F hΩ u r ≫ choiceOut F hΩ v r =
      (Mat_.embedding C').map (choiceValue F u a v) := by
  funext s t
  let : Fintype (AboveIndex Ω r) := (aboveObj F Ω hΩ r).fintype
  refine (Mat_.comp_apply _ _ _ _).trans (Eq.trans ?_
    ((sum_choice_comp hF hu hr (fun _ => 1) v).trans (one_smul ℤ _)))
  exact Finset.sum_congr rfl fun x _ => congrArg (_ ≫ ·) (one_smul ℤ _).symm

omit [Fintype ι] in
/-- A summand followed by a projection to another multidegree is zero. -/
theorem choiceValue_eq_zero (hF : IsSlotAdditive F)
    {u : ∀ i p, (Mat_.embedding (C i)).obj (W i) ⟶ (Ω i).X p} {a : ι → ℤ}
    {v : ∀ i p, (Ω i).X p ⟶ (Mat_.embedding (C i)).obj (W' i)} {i : ι}
    (h : v i (a i) = 0) : choiceValue F u a v = 0 :=
  hF.map_eq_zero _ i (by rw [h, Limits.comp_zero]; rfl)

/-- **The differential on a summand**: in each slot in turn the map is followed by the
differential there, with the sign of the slot. -/
theorem choiceIn_comp_aboveD (hF : IsSlotAdditive F)
    {u : ∀ i p, (Mat_.embedding (C i)).obj (W i) ⟶ (Ω i).X p}
    (hu : ∀ i p, p ≠ a i → u i p = 0) {r : ℤ} (hr : ∑ i, a i = r) (s : ℤ) :
    choiceIn F hΩ u r ≫ aboveD F Ω hΩ r s = ∑ i, operationSign a i •
      choiceIn F hΩ (Function.update u i fun p => u i (a i) ≫ (Ω i).d (a i) p) s := by
  classical
  funext t y
  let : Fintype (AboveIndex Ω r) := (aboveObj F Ω hΩ r).fintype
  rw [mat_sum_apply]
  refine (Mat_.comp_apply _ _ _ _).trans (Eq.trans (Finset.sum_congr rfl fun x _ =>
    Preadditive.comp_sum _ _ _) (Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => ?_)))
  let v : ∀ l p, (Ω l).X p ⟶ (Mat_.embedding (C l)).obj (((Ω l).X (y.1 l).1).X (y.1 l).2) :=
    fun l p => matCol (if l = i then (Ω l).d p (y.1 l).1 else slotHom (𝟙 (Ω l)) p (y.1 l).1)
      (y.1 l).2
  refine Eq.trans ?_ ((sum_choice_comp hF hu hr (fun p => operationSign p i) v).trans
    (congrArg (_ • ·) (congrArg F.map (funext fun l => ?_))))
  · refine Finset.sum_congr rfl fun x _ => congrArg (_ ≫ ·) (congrArg (_ • ·)
      (congrArg F.map (funext fun l => ?_)))
    by_cases h : l = i
    · subst h
      simp only [v, matCol, summandD, if_pos]
    · simp only [v, matCol, if_neg h]
      exact summandId_eq_slotEntry _ _ _
  · refine (comp_matCol _ _ _ _).trans ?_
    refine congrFun (congrFun ?_ PUnit.unit) (y.1 l).2
    by_cases h : l = i
    · subst h
      rw [if_pos rfl, Function.update_self]
    · rw [if_neg h, Function.update_of_ne h]
      generalize ((y.1 l).1 : ℤ) = q
      by_cases hp : q = a l
      · subst hp
        rw [slotHom_self, HomologicalComplex.id_f, Category.comp_id]
      · rw [slotHom_of_ne _ (Ne.symm hp), Limits.comp_zero, hu l _ hp]

/-- **The projection to one multidegree**: isomorphisms in every slot, put together, give the
identity on the summands of that multidegree and zero on the others. -/
theorem choiceOut_comp_choiceIn (hF : IsSlotAdditive F) (hc : StepsByOne c)
    {u : ∀ i p, (Mat_.embedding (C i)).obj (W i) ⟶ (Ω i).X p}
    {v : ∀ i p, (Ω i).X p ⟶ (Mat_.embedding (C i)).obj (W i)}
    (hu : ∀ i p, p ≠ a i → u i p = 0) (hv : ∀ i p, p ≠ a i → v i p = 0)
    (h : ∀ i, v i (a i) ≫ u i (a i) = 𝟙 ((Ω i).X (a i))) (r : ℤ) (x y : AboveIndex Ω r) :
    (choiceOut F hΩ v r ≫ choiceIn F hΩ u r) x y =
      if (fun i => ((x.1 i).1 : ℤ)) = a then (𝟙 (aboveObj F Ω hΩ r) : Mat_.Hom _ _) x y
      else 0 := by
  classical
  have : Unique ((Mat_.embedding C').obj (F.obj W)).ι := inferInstanceAs (Unique PUnit)
  have : ∀ i, Unique ((Mat_.embedding (C i)).obj (W i)).ι := fun i => inferInstanceAs (Unique PUnit)
  refine (Mat_.comp_apply _ _ _ _).trans ((Fintype.sum_unique _).trans ?_)
  refine (F.map_comp _ _).symm.trans ?_
  by_cases hx : (fun i => ((x.1 i).1 : ℤ)) = a
  · rw [if_pos hx]
    refine Eq.trans ?_ (congrFun (congrFun (congrArg (fun f => HomologicalComplex.Hom.f f r)
      (boundedAboveMap_id hΩ hF hc)) x) y)
    refine Eq.trans ?_ (one_smul ℤ _).symm
    refine congrArg F.map (funext fun i => ?_)
    have hxi : ((x.1 i).1 : ℤ) = a i := congrFun hx i
    refine Eq.trans ((Mat_.comp_apply (v i (x.1 i).1) (u i (y.1 i).1) (x.1 i).2 (y.1 i).2).trans
      (Fintype.sum_unique _)).symm ?_
    change _ = slotHom (𝟙 (Ω i)) (x.1 i).1 (y.1 i).1 (x.1 i).2 (y.1 i).2
    by_cases hy : ((y.1 i).1 : ℤ) = a i
    · generalize ((x.1 i).2 : ((Ω i).X (x.1 i).1).ι) = w,
        ((y.1 i).2 : ((Ω i).X (y.1 i).1).ι) = w'
      revert w w'
      rw [hxi, hy, slotHom_self, HomologicalComplex.id_f, h]
      exact fun _ _ => rfl
    · rw [hu i _ hy, Limits.comp_zero, slotHom_of_ne _ (fun e => hy (e.symm.trans hxi))]
  · rw [if_neg hx]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    exact hF.map_eq_zero _ i ((congrArg (· ≫ _) (congrFun (congrFun (hv i _ hi) (x.1 i).2)
      PUnit.unit)).trans Limits.zero_comp)

end BarNatan

end
