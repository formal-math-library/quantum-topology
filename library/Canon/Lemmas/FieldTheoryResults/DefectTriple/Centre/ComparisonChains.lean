/-
Inner anodyne chains on the shapes of diagrams under an action.
-/
import Canon.Lemmas.HigherCat.Nerve
import Canon.Lemmas.InfinityCat.CatElements.NerveToggle
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.ActionSections

/-!
# Chains of slots and of places of comparisons

The chains of slots with no pair or no action include into the nerve of the slots by an inner
anodyne extension: the others are paired by the pushforward.  So do, in the places of a diagram
under an action, the fixed chains and those without the module colour: the others are paired by
the first copy of their least place of the second one.

## Main results

* `FieldTheoryResults.DefectTriple.ActionSlot.innerAnodyneExtensions_legs_sup_act`.
* `FieldTheoryResults.DefectTriple.Comparison.innerAnodyneExtensions_fixed_sup_cylinder`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat

noncomputable section

namespace FieldTheoryResults.DefectTriple

/-- The chains with a property include into the nerve by an inner anodyne extension when a
toggle pairs all the others. -/
theorem innerAnodyneExtensions_chainsWith {U : Type u} [PartialOrder U] {Q : Set U → Prop}
    {hQ : ∀ ⦃A B : Set U⦄, A ⊆ B → Q B → Q A} (T : NerveToggle Q (fun _ => True)) :
    innerAnodyneExtensions (chainsWith Q hQ).ι := by
  let R : (nerve U).Subcomplex := chainsWith (fun _ => True) fun _ _ _ h => h
  let B := NerveToggle.base (R := fun _ : Set U => True) hQ fun _ _ _ h => h
  have hι : IsIso R.ι := by
    have : ∀ d, IsIso (R.ι.app d) := fun d => (isIso_iff_bijective _).2
      ⟨fun _ _ h => Subtype.ext h, fun x => ⟨⟨x, trivial⟩, rfl⟩⟩
    exact NatIso.isIso_of_isIso_app R.ι
  let e : (B : SSet.{u}) ≅ (chainsWith Q hQ : SSet.{u}) :=
    { hom := Subcomplex.lift (B.ι ≫ R.ι) (by
        rintro d _ ⟨x, rfl⟩
        exact x.2)
      inv := Subcomplex.lift (Subcomplex.lift (chainsWith Q hQ).ι (B := R) fun _ _ _ => trivial)
        (by
          rintro d _ ⟨x, rfl⟩
          exact x.2)
      hom_inv_id := rfl
      inv_hom_id := rfl }
  exact (innerAnodyneExtensions.arrow_mk_iso_iff
    (Arrow.isoMk e (@asIso _ _ _ _ R.ι hι) (by rfl))).1 (T.innerAnodyneExtensions hQ _)

/-- A chain of places with the given places. -/
theorem exists_nerve_obj_eq {X Y : Type u} [PartialOrder X] [PartialOrder Y] (g : Y →o X)
    (hg : ∀ a b, g a ≤ g b → a ≤ b) {d : SimplexCategoryᵒᵖ} (x : (nerve X).obj d)
    (h : ∀ i, ∃ y, g y = x.obj i) : ∃ y, (nerveMap g.monotone.functor).app d y = x := by
  choose y hy using h
  have hm : Monotone y := fun i j hij => hg _ _ (by
    rw [hy, hy]
    exact leOfHom (x.map (homOfLE hij)))
  exact ⟨hm.functor, CategoryTheory.Functor.ext hy fun _ _ _ => Subsingleton.elim _ _⟩

namespace ActionSlot

/-- The pushforward acts. -/
theorem pushed_le_acted : pushed.{u} ≤ acted :=
  Or.inr (Or.inr ⟨rfl, rfl⟩)

/-- The edge from the pushforward to the end of the action. -/
def actEdge : Δ[1] ⟶ nerve ActionSlot.{u} :=
  SSet.yonedaEquiv.symm (edgeOfLE pushed_le_acted)

/-- The places of the edge from the pushforward to the end of the action. -/
theorem actEdge_obj {d : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{u}).obj d)
    (i : Fin (d.unop.len + 1)) : (actEdge.app d t).obj i =
      if stdSimplex.asOrderHom t i = 0 then pushed else acted := by
  change (edgeOfLE pushed_le_acted).obj (stdSimplex.asOrderHom t i) = _
  generalize stdSimplex.asOrderHom t i = k
  fin_cases k <;> rfl

instance : Mono actEdge.{u} :=
  (NatTrans.mono_iff_mono_app _).2 fun d => (mono_iff_injective _).2 fun t t' h =>
    SSet.stdSimplex.ext _ _ fun i => by
      have := congrArg (fun y : (nerve ActionSlot.{u}).obj d => y.obj i) h
      simp only [actEdge_obj] at this
      change stdSimplex.asOrderHom t i = stdSimplex.asOrderHom t' i
      generalize stdSimplex.asOrderHom t i = k, stdSimplex.asOrderHom t' i = k' at this
      fin_cases k <;> fin_cases k' <;> first | rfl | exact absurd this (by decide)

/-- The legs of a pair among the slots. -/
def legs : nerve ActionLeg.{u} ⟶ nerve ActionSlot.{u} :=
  nerveMap (OrderHom.Subtype.val _).monotone.functor

instance : Mono legs.{u} :=
  (NatTrans.mono_iff_mono_app _).2 fun d => (mono_iff_injective _).2 fun _ _ h =>
    CategoryTheory.Functor.ext
      (fun i => Subtype.ext (congrArg (fun z : (nerve ActionSlot.{u}).obj d => z.obj i) h))
      fun _ _ _ => Subsingleton.elim _ _

/-- The pairing by the pushforward of the chains with a pair and an action. -/
def pushToggle : NerveToggle (fun A : Set ActionSlot.{u} => pair ∉ A ∨ acted ∉ A)
    fun _ => True where
  pivot _ := pushed
  rank _ := 0
  comparable {s} hs _ h y hy := by
    rw [not_or, not_not, not_not] at h
    cases y with
    | pair => exact Or.inl (Or.inr (Or.inl rfl))
    | projected =>
      exact absurd (hs.total hy h.2) (by decide)
    | pushed => exact Or.inl le_rfl
    | acted => exact Or.inr pushed_le_acted
  exists_lt {s} _ _ h := by
    rw [not_or, not_not, not_not] at h
    exact ⟨pair, h.1, lt_of_le_of_ne (Or.inr (Or.inl rfl)) nofun⟩
  exists_gt {s} _ _ h := by
    rw [not_or, not_not, not_not] at h
    exact ⟨acted, h.2, lt_of_le_of_ne pushed_le_acted nofun⟩
  insert_mem _ _ _ _ := ⟨trivial, rfl⟩
  erase_mem {s} _ _ h _ := by
    classical
    refine ⟨?_, rfl⟩
    rw [not_or, not_not, not_not] at h ⊢
    simp only [Finset.coe_erase, Set.mem_sdiff, Set.mem_singleton_iff]
    exact ⟨⟨h.1, nofun⟩, h.2, nofun⟩
  rank_lt _ _ _ ht _ _ _ hs hts _ := absurd hts hs

/-- **The legs and the action generate the slots.** -/
theorem innerAnodyneExtensions_legs_sup_act :
    innerAnodyneExtensions (Subcomplex.range legs.{u} ⊔ Subcomplex.range actEdge.{u}).ι := by
  suffices Subcomplex.range legs.{u} ⊔ Subcomplex.range actEdge.{u} =
      chainsWith (fun A : Set ActionSlot.{u} => pair ∉ A ∨ acted ∉ A)
        (fun _ _ h => Or.imp (fun hB hA => hB (h hA)) fun hB hA => hB (h hA)) from
    this ▸ innerAnodyneExtensions_chainsWith pushToggle
  refine le_antisymm (sup_le ?_ ?_) fun d x hx => ?_
  · rintro d _ ⟨y, rfl⟩
    refine Or.inr ?_
    rintro ⟨i, hi⟩
    exact (y.obj i).2 hi
  · rintro d _ ⟨t, rfl⟩
    refine Or.inl ?_
    rintro ⟨i, hi⟩
    rw [actEdge_obj] at hi
    split_ifs at hi
  · by_cases ha : acted ∈ Set.range x.obj
    · have hp := (hx : pair ∉ Set.range x.obj ∨ _).resolve_right (not_not.2 ha)
      obtain ⟨j, hj⟩ := ha
      have hv : ∀ i, x.obj i = pushed ∨ x.obj i = acted := fun i => by
        have h : x.obj i ≤ x.obj j ∨ x.obj j ≤ x.obj i :=
          (le_total i j).imp (fun e => leOfHom (x.map (homOfLE e)))
            fun e => leOfHom (x.map (homOfLE e))
        rw [hj] at h
        revert h
        generalize hxi : x.obj i = a
        cases a with
        | pair => exact absurd ⟨i, hxi⟩ hp
        | projected => exact fun h => absurd h (by decide)
        | pushed => exact fun _ => Or.inl rfl
        | acted => exact fun _ => Or.inr rfl
      refine Or.inr ⟨stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
        ⟨fun i => if x.obj i = pushed then 0 else 1, fun i j hij => ?_⟩), ?_⟩
      · exact (by decide : ∀ a b : ActionSlot.{u}, (a = pushed ∨ a = acted) →
          (b = pushed ∨ b = acted) → a ≤ b →
            (if a = pushed then (0 : Fin 2) else 1) ≤ if b = pushed then 0 else 1)
          _ _ (hv i) (hv j) (leOfHom (x.map (homOfLE hij)))
      · refine CategoryTheory.Functor.ext (fun i => ?_) fun _ _ _ => Subsingleton.elim _ _
        refine (actEdge_obj _ i).trans ?_
        change (if (if x.obj i = pushed then (0 : Fin 2) else 1) = 0 then pushed else acted) = _
        rcases hv i with e | e <;> simp [e]
    · exact Or.inl (exists_nerve_obj_eq (OrderHom.Subtype.val (fun s : ActionSlot.{u} => s ≠ acted))
        (fun _ _ h => h) x fun i => ⟨⟨x.obj i, fun e => ha ⟨i, e⟩⟩, rfl⟩)

end ActionSlot

namespace Comparison

/-- The two copies of a slot. -/
def place : (Bool × ActionSlot.{u}) →o Comparison.{u} where
  toFun := WithBot.some
  monotone' _ _ h := WithBot.coe_le_coe.2 h

/-- The first copy of a slot. -/
def firstPlace : ActionSlot.{u} ⥤ Comparison.{u} :=
  (Monotone.functor (f := fun s => place (false, s)) fun _ _ h =>
    place.monotone (Prod.mk_le_mk.2 ⟨le_rfl, h⟩))

/-- The second copy of a slot. -/
def secondPlace : ActionSlot.{u} ⥤ Comparison.{u} :=
  (Monotone.functor (f := fun s => place (true, s)) fun _ _ h =>
    place.monotone (Prod.mk_le_mk.2 ⟨le_rfl, h⟩))

/-- The first copy maps to the second. -/
def copies : firstPlace.{u} ⟶ secondPlace.{u} where
  app _ := homOfLE (WithBot.coe_le_coe.2 (Prod.mk_le_mk.2 ⟨Bool.false_le _, le_rfl⟩))
  naturality _ _ _ := Subsingleton.elim _ _

/-- The cylinder of slots between the two copies. -/
def cylinder : nerve ActionSlot.{u} ⊗ Δ[1] ⟶ nerve Comparison.{u} :=
  HigherCat.nerveHomotopyMap copies

/-- The places of the cylinder. -/
theorem cylinder_obj {d : SimplexCategoryᵒᵖ} (x : (nerve ActionSlot.{u}).obj d)
    (t : (Δ[1] : SSet.{u}).obj d) (i : Fin (d.unop.len + 1)) :
    (cylinder.app d (x, t)).obj i =
      place (decide (stdSimplex.asOrderHom t i = 1), x.obj i) := by
  change (HigherCat.natTransCylinder copies.{u}).obj (stdSimplex.asOrderHom t i, x.obj i) = _
  generalize stdSimplex.asOrderHom t i = k
  fin_cases k <;> rfl

instance : Mono cylinder.{u} :=
  (NatTrans.mono_iff_mono_app _).2 fun d => (mono_iff_injective _).2 fun ⟨x, t⟩ ⟨x', t'⟩ h => by
    have hi : ∀ i, (decide (stdSimplex.asOrderHom t i = 1), x.obj i) =
        (decide (stdSimplex.asOrderHom t' i = 1), x'.obj i) := fun i => by
      have := congrArg (fun y : (nerve Comparison.{u}).obj d => y.obj i) h
      simp only [cylinder_obj] at this
      exact WithBot.coe_inj.1 this
    refine Prod.ext (CategoryTheory.Functor.ext (fun i => congrArg Prod.snd (hi i))
      fun _ _ _ => Subsingleton.elim _ _) (SSet.stdSimplex.ext _ _ fun i => ?_)
    have := congrArg Prod.fst (hi i)
    change stdSimplex.asOrderHom t i = stdSimplex.asOrderHom t' i
    generalize stdSimplex.asOrderHom t i = k, stdSimplex.asOrderHom t' i = k' at this
    fin_cases k <;> fin_cases k' <;> first | rfl | simp at this

/-- All places are in the first copy, or of the module colour, or none is the module colour of
the base. -/
def IsBase (A : Set Comparison.{u}) : Prop :=
  (∀ a ∈ A, ∀ s, a ≠ second s) ∨ (∀ a ∈ A, (forget a).IsModule) ∨ ⊥ ∉ A

open scoped Classical in
/-- The first copy of the least slot with a property. -/
def leastPlace (P : ActionSlot.{u} → Prop) : Comparison.{u} :=
  if h : ∃ σ, P σ ∧ ∀ τ, P τ → σ ≤ τ then place (false, h.choose) else ⊥

/-- The least slot of the second copy in a chain, in the first copy. -/
def pivot (A : Finset Comparison.{u}) : Comparison.{u} :=
  leastPlace fun τ => second τ ∈ A

/-- The pivot is the first copy of the least slot of the second copy. -/
theorem exists_pivot {A : Finset Comparison.{u}}
    (hA : IsChain (· ≤ ·) (↑A : Set Comparison.{u})) (h : ¬ IsBase (↑A : Set Comparison.{u})) :
    ∃ σ, second σ ∈ A ∧ (∀ τ, second τ ∈ A → σ ≤ τ) ∧ pivot A = place (false, σ) := by
  classical
  obtain ⟨h₁, -, -⟩ : (¬ ∀ a ∈ A, ∀ s, a ≠ second s) ∧ _ ∧ _ := by
    simpa only [IsBase, not_or, Finset.mem_coe] using h
  simp only [ne_eq, not_forall, not_not] at h₁
  obtain ⟨a, ha, s, rfl⟩ := h₁
  obtain ⟨σ, hσ⟩ := (Finset.univ.filter fun τ => second τ ∈ A).exists_minimal
    ⟨s, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩⟩
  have hσA : second σ ∈ A := (Finset.mem_filter.1 hσ.1).2
  have hle : ∀ τ, second τ ∈ A → σ ≤ τ := fun τ hτ =>
    (hA.total hσA hτ).elim (fun e => (WithBot.coe_le_coe.1 e).2) fun e =>
      hσ.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hτ⟩) (WithBot.coe_le_coe.1 e).2
  have hex : ∃ σ, second σ ∈ A ∧ ∀ τ, second τ ∈ A → σ ≤ τ := ⟨σ, hσA, hle⟩
  refine ⟨σ, hσA, hle, ?_⟩
  rw [pivot, leastPlace, dif_pos hex]
  exact congrArg (fun τ => place (false, τ))
    (le_antisymm (hex.choose_spec.2 σ hσA) (hle _ hex.choose_spec.1))

/-- The pivot depends only on the slots of the second copy. -/
theorem pivot_congr {A B : Finset Comparison.{u}} (h : ∀ τ, second τ ∈ A ↔ second τ ∈ B) :
    pivot A = pivot B :=
  congrArg leastPlace (funext fun τ => propext (h τ))

open scoped Classical in
/-- The pairing of the chains through the module colour which are not given. -/
def baseToggle : NerveToggle IsBase.{u} fun _ => True where
  pivot := pivot
  rank A := (A.filter fun a => ∃ τ, a = second τ).card
  comparable {A} hA _ h y hy := by
    obtain ⟨σ, hσ, hle, e⟩ := exists_pivot hA h
    rw [e]
    rcases y with _ | ⟨i, r⟩
    · exact Or.inl bot_le
    · cases i
      · refine Or.inl (WithBot.coe_le_coe.2 (Prod.mk_le_mk.2 ⟨le_rfl, ?_⟩))
        rcases hA.total hy hσ with e' | e'
        · exact (WithBot.coe_le_coe.1 e').2
        · exact absurd (WithBot.coe_le_coe.1 e').1 (show ¬ true ≤ false by decide)
      · exact Or.inr (WithBot.coe_le_coe.2 (Prod.mk_le_mk.2 ⟨Bool.false_le _, hle r hy⟩))
  exists_lt {A} hA _ h := by
    obtain ⟨σ, hσ, hle, e⟩ := exists_pivot hA h
    rw [e]
    exact ⟨⊥, not_not.1 fun hb => h (Or.inr (Or.inr hb)), WithBot.bot_lt_coe _⟩
  exists_gt {A} hA _ h := by
    obtain ⟨σ, hσ, hle, e⟩ := exists_pivot hA h
    rw [e]
    exact ⟨second σ, hσ, lt_of_le_of_ne
      (WithBot.coe_le_coe.2 (Prod.mk_le_mk.2 ⟨Bool.false_le _, le_rfl⟩))
      fun e' => Bool.false_ne_true (congrArg Prod.fst (WithBot.coe_inj.1 e'))⟩
  insert_mem {A} hA _ h _ := by
    let _ : DecidableEq Comparison.{u} := Classical.decEq _
    obtain ⟨σ, hσ, hle, e⟩ := exists_pivot hA h
    refine ⟨trivial, pivot_congr fun τ => ?_⟩
    rw [Finset.mem_insert, or_iff_right]
    rw [e]
    exact fun e' => Bool.false_ne_true (congrArg Prod.fst (WithBot.coe_inj.1 e')).symm
  erase_mem {A} hA _ h _ := by
    let _ : DecidableEq Comparison.{u} := Classical.decEq _
    obtain ⟨σ, hσ, hle, e⟩ := exists_pivot hA h
    have hne : ∀ τ, second τ ≠ pivot A := fun τ e' => by
      rw [e] at e'
      exact Bool.false_ne_true (congrArg Prod.fst (WithBot.coe_inj.1 e')).symm
    refine ⟨fun hb => ?_, pivot_congr fun τ => by simp [Finset.mem_erase, hne]⟩
    rw [IsBase, not_or, not_or, not_not] at h
    rcases hb with hb | hb | hb
    · exact hb (second σ) (Finset.mem_erase.2 ⟨hne σ, hσ⟩) σ rfl
    · refine h.2.1 fun a ha => ?_
      by_cases ha' : a = pivot A
      · rw [ha', e]
        exact hb (second σ) (Finset.mem_erase.2 ⟨hne σ, hσ⟩)
      · exact hb a (Finset.mem_erase.2 ⟨ha', ha⟩)
    · refine hb (Finset.mem_erase.2 ⟨?_, h.2.2⟩)
      rw [e]
      exact (WithBot.coe_ne_bot).symm
  rank_lt {A B} hB _ hB' hpB hA _ hA' hpA hBA hsub := by
    obtain ⟨σ, hσ, hle, e⟩ := exists_pivot hB hB'
    obtain ⟨σ', hσ', hle', e'⟩ := exists_pivot hA hA'
    have hs : ∀ τ, second τ ∈ A → second τ ∈ B := fun τ hτ =>
      ((@Finset.mem_insert _ (Classical.decEq _) _ _ _).1 (hsub hτ)).resolve_left fun e'' => by
        rw [e] at e''
        exact Bool.false_ne_true (congrArg Prod.fst (WithBot.coe_inj.1 e'')).symm
    have hσA : second σ ∉ A := fun hc => hpA (by
      rw [e', le_antisymm (hle' σ hc) (hle σ' (hs σ' hσ')), ← e]
      exact hBA)
    refine Finset.card_lt_card ⟨fun a ha => ?_, fun hc => ?_⟩
    · obtain ⟨ha, τ, rfl⟩ := Finset.mem_filter.1 ha
      exact Finset.mem_filter.2 ⟨hs τ ha, τ, rfl⟩
    · exact hσA (Finset.mem_filter.1 (hc (Finset.mem_filter.2 ⟨hσ, σ, rfl⟩))).1

/-- **The fixed chains and the cylinder of slots generate the comparisons.** -/
theorem innerAnodyneExtensions_fixed_sup_cylinder :
    innerAnodyneExtensions (Subcomplex.range fixedChains.{u}.ι ⊔ Subcomplex.range cylinder).ι := by
  suffices Subcomplex.range fixedChains.{u}.ι ⊔ Subcomplex.range cylinder =
      chainsWith IsBase (fun _ _ h => Or.imp (fun hB a ha => hB a (h ha))
        (Or.imp (fun hB a ha => hB a (h ha)) fun hB ha => hB (h ha))) from
    this ▸ innerAnodyneExtensions_chainsWith baseToggle
  refine le_antisymm (sup_le ?_ ?_) fun d x hx => ?_
  · rintro d _ ⟨⟨x, hx⟩, rfl⟩
    refine hx.imp ?_ fun h => Or.inl ?_
    · rintro h _ ⟨i, rfl⟩
      exact h (SimplexCategory.const ⦋0⦌ d.unop i)
    · rintro _ ⟨i, rfl⟩
      exact h (SimplexCategory.const ⦋0⦌ d.unop i)
  · rintro d _ ⟨⟨y, t⟩, rfl⟩
    refine Or.inr (Or.inr ?_)
    rintro ⟨i, hi⟩
    exact WithBot.coe_ne_bot ((cylinder_obj y t i).symm.trans hi)
  · rcases hx with h | h | h
    · exact Or.inl ⟨⟨x, Or.inl fun φ => h _ ⟨_, rfl⟩⟩, rfl⟩
    · exact Or.inl ⟨⟨x, Or.inr fun φ => h _ ⟨_, rfl⟩⟩, rfl⟩
    · have hv : ∀ i, ∃ p, x.obj i = place p := fun i => by
        cases hxi : x.obj i with
        | none => exact absurd ⟨i, hxi⟩ h
        | some p => exact ⟨p, rfl⟩
      choose p hp using hv
      have hm : ∀ i j, i ≤ j → p i ≤ p j := fun i j hij => WithBot.coe_le_coe.1 (by
        have := leOfHom (x.map (homOfLE hij))
        rwa [hp i, hp j] at this)
      refine Or.inr ⟨((Monotone.functor (f := fun i => (p i).2) fun i j h => (hm i j h).2 :),
        stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
          ⟨fun i => if (p i).1 then 1 else 0, fun i j h => ?_⟩)), ?_⟩
      · have := (hm i j h).1
        revert this
        dsimp only
        cases (p i).1 <;> cases (p j).1 <;> decide
      · refine CategoryTheory.Functor.ext (fun i => ?_) fun _ _ _ => Subsingleton.elim _ _
        refine (cylinder_obj _ _ i).trans ((hp i).trans ?_).symm
        change _ = place (decide ((if (p i).1 then (1 : Fin 2) else 0) = 1), (p i).2)
        cases hi : (p i).1 <;> exact congrArg place (Prod.ext hi rfl)

end Comparison

end FieldTheoryResults.DefectTriple

end
