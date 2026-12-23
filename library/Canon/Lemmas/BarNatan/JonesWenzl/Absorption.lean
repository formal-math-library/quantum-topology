/-
A tensor-type complex in which all columns but one are contractible.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.SlotColumns

/-!
# Absorption of all columns but the top one

If the choices outside a slot have one distinguished value of largest degree and the columns of
all other values are contractible, the tensor-type complex is homotopy equivalent to the
distinguished column.  For a projector in the other slot, whose distinguished summand is the
identity tangle in degree `0`, this is the absorption `C ⊗ P ≃ C` behind uniqueness and
idempotence.

* `BarNatan.nonempty_homotopyEquiv_topColumn`: the general statement;
* `BarNatan.nonempty_homotopyEquiv_topColumn_two`: two slots, the other complex being zero in
  positive degrees.
-/

open CategoryTheory Limits HomologicalComplex

namespace BarNatan

universe v u

variable {ι : Type} [Fintype ι] [LinearOrder ι]
variable {C : ι → Type u} [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)]
variable {C' : Type u} [Category.{v} C'] [Preadditive C']
variable {c : ComplexShape ℤ} {F : (∀ i, C i) ⥤ C'}
variable {Ω : ∀ i, HomologicalComplex (Mat_ (C i)) c} {hΩ : ∀ i, boundedAbove (Ω i)}

/-- If outside the slot `i` no choice has a larger degree than that of `x₀`, whose other degrees
are zero, and the columns of all other choices are contractible, the total complex is homotopy
equivalent to the column of `x₀`, which is the image of `Ω i`. -/
theorem nonempty_homotopyEquiv_topColumn (hF : IsSlotAdditive F) (hc : StepsByOne c) (i : ι)
    (x₀ : ∀ l, ComplexSummand (Ω l)) (hx₀ : ∀ l, l ≠ i → ((x₀ l).1 : ℤ) = 0)
    (hmax : ∀ x, slotRest Ω i x ≠ slotRest Ω i x₀ → restDegree Ω i (slotRest Ω i x) ≤ 0)
    (h : ∀ x, slotRest Ω i x ≠ slotRest Ω i x₀ →
      haveI := hF.additive_slotFunctor i (chosenObj Ω x)
      (((slotFunctor F i (chosenObj Ω x)).mapMat_.mapHomologicalComplex c).obj
        (Ω i)).IsContractibleOn Set.univ) :
    haveI := hF.additive_slotFunctor i (chosenObj Ω x₀)
    Nonempty (HomotopyEquiv (boundedAboveOperation F hF hc Ω hΩ)
      (((slotFunctor F i (chosenObj Ω x₀)).mapMat_.mapHomologicalComplex c).obj (Ω i))) := by
  classical
  have := hF.additive_slotFunctor i (chosenObj Ω x₀)
  obtain ⟨e, he, hrel⟩ := hc.exists_sign_rel_iff
  have h0 : restDegree Ω i (slotRest Ω i x₀) = 0 :=
    Finset.sum_eq_zero fun l _ => hx₀ l l.2
  obtain ⟨col⟩ := nonempty_slotColumn_iso (hΩ := hΩ) hF hc i he hrel x₀ hx₀
  set T := boundedAboveOperation F hF hc Ω hΩ
  set k₀ := slotRest Ω i x₀
  have hw := isFilteredLabel_slotRest (hΩ := hΩ) hF hc i he hrel
  -- the value that the coarse label takes on the distinguished column
  let v₀ : Bool := decide (e = 1)
  let q : (∀ l : {l : ι // l ≠ i}, ComplexSummand (Ω l)) → Bool := fun k =>
    if k = k₀ then v₀ else !v₀
  have hq₀ : ∀ k, q k = v₀ ↔ k = k₀ := fun k => by
    by_cases hk : k = k₀ <;> simp [q, hk]
  have hlev : ∀ r (a : (T.X r).ι), slotLabel (Ω := Ω) hF hc hΩ i r a ≠ k₀ →
      restDegree Ω i (slotLabel (Ω := Ω) hF hc hΩ i r a) ≤ 0 := fun r a ha => hmax _ ha
  have hp : ∀ r s a b, q (slotLabel (Ω := Ω) hF hc hΩ i r a) = true →
      q (slotLabel (Ω := Ω) hF hc hΩ i s b) = false → T.d r s a b = 0 := by
    intro r s a b ha hb
    by_contra hne
    rcases hw r s a b hne with h' | h'
    · rw [h', hb] at ha
      exact Bool.false_ne_true ha
    · simp only at h'
      by_cases he1 : e = 1
      · have hv : v₀ = true := by simp [v₀, he1]
        have hak := (hq₀ _).1 (ha.trans hv.symm)
        have hbk : slotLabel (Ω := Ω) hF hc hΩ i s b ≠ k₀ := fun hk => by
          rw [(hq₀ _).2 hk, hv] at hb
          exact Bool.false_ne_true hb.symm
        have h1 := hlev s b hbk
        rw [hak, he1, h0] at h'
        omega
      · have hv : v₀ = false := by simp [v₀, he1]
        have hbk := (hq₀ _).1 (hb.trans hv.symm)
        have hak : slotLabel (Ω := Ω) hF hc hΩ i r a ≠ k₀ := fun hk => by
          rw [(hq₀ _).2 hk, hv] at ha
          exact Bool.false_ne_true ha
        have h1 := hlev r a hak
        have he' : e = -1 := by
          rcases Int.eq_one_or_neg_one_of_mul_eq_one he with h2 | h2
          · exact absurd h2 he1
          · exact h2
        rw [hbk, h0, he'] at h'
        omega
  have hqf := T.isFilteredLabel_of_bool _ hp
  have hU : (∀ r s, c.Rel r s → r ∈ (Set.univ : Set ℤ) → s ∈ (Set.univ : Set ℤ)) ∨
      ∀ r s, c.Rel r s → s ∈ (Set.univ : Set ℤ) → r ∈ (Set.univ : Set ℤ) :=
    Or.inl fun _ _ _ _ => Set.mem_univ _
  have hothers : (T.summandPart (fun r a => q (slotLabel (Ω := Ω) hF hc hΩ i r a)) subLevel hqf
      (!v₀)).IsContractibleOn Set.univ := by
    refine isContractibleOn_summandPart_of_parts hw q hqf _ hU fun k hk => ?_
    refine isContractibleOn_slotColumn hF hc i he hrel k fun x hx => ?_
    refine (h x fun e' => ?_).mono (Set.subset_univ _)
    rw [(hq₀ _).2 (hx.symm.trans e')] at hk
    simp at hk
  have hcol : Nonempty (T.summandPart (fun r a => q (slotLabel (Ω := Ω) hF hc hΩ i r a)) subLevel
      hqf v₀ ≅ T.summandPart (slotLabel (Ω := Ω) hF hc hΩ i) _ hw k₀) :=
    ⟨isoOfSummandEquiv (fun r => Equiv.subtypeEquivRight fun a => hq₀ _) (fun r a => Iso.refl _)
      fun r s _ a b => (Category.comp_id _).trans (Category.id_comp _).symm⟩
  obtain ⟨isoCol⟩ := hcol
  have hmain : Nonempty (HomotopyEquiv T
      (T.summandPart (fun r a => q (slotLabel (Ω := Ω) hF hc hΩ i r a)) subLevel hqf v₀)) := by
    cases hv : v₀
    · rw [hv, Bool.not_false] at hothers
      obtain ⟨E, -⟩ := exists_homotopyEquiv_summandPart_false T _ hp hothers
      exact ⟨E⟩
    · rw [hv, Bool.not_true] at hothers
      obtain ⟨E, -⟩ := exists_homotopyEquiv_summandPart_true T _ hp hothers
      exact ⟨E.symm⟩
  obtain ⟨E⟩ := hmain
  exact ⟨E.trans (HomotopyEquiv.ofIso (isoCol ≪≫ col))⟩

section Two

variable {D : Fin 2 → Type u} [∀ i, Category.{v} (D i)] [∀ i, Preadditive (D i)]
variable {G : (∀ i, D i) ⥤ C'} {Θ : ∀ i, HomologicalComplex (Mat_ (D i)) c}
  {hΘ : ∀ i, boundedAbove (Θ i)}

/-- Two slots `i`, `j`: if `Θ j` is zero in positive degrees, `z` is one of its summands in degree
`0`, and the slot functor of every other summand of `Θ j` maps `Θ i` to a contractible complex,
the total complex is homotopy equivalent to the image of `Θ i` at `z`. -/
theorem nonempty_homotopyEquiv_topColumn_two (hG : IsSlotAdditive G) (hc : StepsByOne c)
    {i j : Fin 2} (hij : i ≠ j) (x₀ : ∀ l, ComplexSummand (Θ l)) (hz : ((x₀ j).1 : ℤ) = 0)
    (hpos : ∀ p, 0 < p → IsZero ((Θ j).X p))
    (h : ∀ x : ∀ l, ComplexSummand (Θ l), x j ≠ x₀ j →
      haveI := hG.additive_slotFunctor i (chosenObj Θ x)
      (((slotFunctor G i (chosenObj Θ x)).mapMat_.mapHomologicalComplex c).obj
        (Θ i)).IsContractibleOn Set.univ) :
    haveI := hG.additive_slotFunctor i (chosenObj Θ x₀)
    Nonempty (HomotopyEquiv (boundedAboveOperation G hG hc Θ hΘ)
      (((slotFunctor G i (chosenObj Θ x₀)).mapMat_.mapHomologicalComplex c).obj (Θ i))) := by
  have hl : ∀ l, l ≠ i → l = j := fun l hl => by omega
  refine nonempty_homotopyEquiv_topColumn hG hc i x₀ (fun l hl' => ?_) (fun x hx => ?_)
    fun x hx => h x fun e => hx (funext fun l => ?_)
  · obtain rfl := hl l hl'
    exact hz
  · have : restDegree Θ i (slotRest Θ i x) = ((x j).1 : ℤ) :=
      Finset.sum_eq_single_of_mem (⟨j, hij.symm⟩ : {l // l ≠ i}) (Finset.mem_univ _)
        fun l _ hne => absurd (Subtype.ext (hl l l.2)) hne
    rw [this]
    exact not_lt.1 fun h0 => (x j).1.2 (hpos _ h0)
  · obtain ⟨l, hl'⟩ := l
    obtain rfl := hl l hl'
    exact e

end Two

end BarNatan
