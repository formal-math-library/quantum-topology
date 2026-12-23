/-
The identity of an oriented resolution does not factor through saddles that merge circles.
-/
import Canon.ClarkMorrisonWalker.Cube
import Canon.Lemmas.ClarkMorrisonWalker.SaddleClass
import Canon.Lemmas.ClarkMorrisonWalker.DottedDiscs
import Canon.Lemmas.ClarkMorrisonWalker.Components

/-!
# Dotted circles under merging saddles

Discs with one dot under all circles of an oriented resolution have value one closed by discs
without dots.  If a saddle out of it joins two circles, the two dots come to one component,
whatever follows, so the value is zero.  So the identity of such a resolution is no combination
of morphisms through saddles of this kind.

## Main results

* `ClarkMorrisonWalker.MergeValue.id_ne_sum_edgeMap_comp`.
-/

noncomputable section

namespace ClarkMorrisonWalker

open CategoryTheory Sum

namespace DisorientedSurface

variable {S T U : DisorientedSmoothing} (f : DisorientedSurface S T) (g : DisorientedSurface T U)

/-- Regions in one component of the first surface are in one component of the glued surface. -/
theorem compOf_comp_left {r r' : f.Region} (h : f.compOf r = f.compOf r') :
    (f.comp g).compOf (Quot.mk _ (inl r)) = (f.comp g).compOf (Quot.mk _ (inl r')) :=
  (f.componentComp g).injective (congrArg (fun c => Quot.mk _ (inl c)) h)

/-- A component keeps its dots under gluing. -/
theorem dotsOn_le_comp (r : f.Region) :
    f.dotsOn (f.compOf r) ≤ (f.comp g).dotsOn ((f.comp g).compOf (Quot.mk _ (inl r))) := by
  classical
  refine le_of_le_of_eq ?_ (fiberSum_fiberSum (Sum.elim f.dots g.dots) (Quot.mk _)
    (f.comp g).compOf _).symm
  rw [fiberSum_elim]
  refine le_trans ?_ (Nat.le_add_right _ _)
  have := Fintype.ofFinite f.Region
  simp only [dotsOn, fiberSum, finsum_eq_sum_of_fintype]
  refine Finset.sum_le_sum fun x _ => ?_
  split_ifs with h₁ h₂
  · exact le_rfl
  · exact absurd (f.compOf_comp_left g h₁) h₂
  · exact Nat.zero_le _
  · exact le_rfl

end DisorientedSurface

namespace MergeValue

open ClosedValue

variable {R : Type} [CommRing R] [Algebra R (ZMod 2)] {ω : Rˣ}

/-- The closed morphisms that have a lift of value zero. -/
def zeroValue : Submodule R
    ((DisCob.of DisorientedSmoothing.empty : DisCob R ω) ⟶
      DisCob.of DisorientedSmoothing.empty) where
  carrier := {x | ∃ z, x = (DisCob.classFunctor R ω).map z ∧ combinationValue z = 0}
  zero_mem' := ⟨0, ((DisCob.classFunctor R ω).map_zero _ _).symm, map_zero _⟩
  add_mem' := by
    rintro x y ⟨z, rfl, hz⟩ ⟨w, rfl, hw⟩
    exact ⟨z + w, ((DisCob.classFunctor R ω).map_add).symm, by rw [map_add, hz, hw, add_zero]⟩
  smul_mem' := by
    rintro c x ⟨z, rfl, hz⟩
    exact ⟨c • z, rfl, by rw [map_smul, hz, smul_zero]⟩

/-- A closed cobordism of value one has no lift of value zero. -/
theorem notMem_zeroValue (f : DisorientedCobordism DisorientedSmoothing.empty
    DisorientedSmoothing.empty) (hf : cobordismValue f = 1) :
    (DisCob.ofCobordism f : (DisCob.of DisorientedSmoothing.empty : DisCob R ω) ⟶ _) ∉
      zeroValue := by
  rintro ⟨z, hz, h0⟩
  let s₁ : Free.of R DisorientedSmoothing.empty ⟶
      Free.of R DisorientedSmoothing.empty := Finsupp.single f 1
  have h1 : combinationValue (s₁ - z) = 0 := combinationValue_eq_zero (ω := ω)
    ((CategoryTheory.Quotient.functor_map_eq_iff (relationRel ω) s₁ z).1 hz)
  rw [map_sub, h0, sub_zero] at h1
  have hs : combinationValue s₁ = 1 :=
    ((Finsupp.linearCombination_single _ _ _).trans (one_smul _ _)).trans hf
  exact zero_ne_one (h1.symm.trans hs)

/-- A surface from nothing on which one component has two dots closes to value zero. -/
theorem comp_mem_zeroValue {S : DisorientedSmoothing}
    (Y : DisorientedSurface DisorientedSmoothing.empty S) (r : Y.Region)
    (hr : 2 ≤ Y.dotsOn (Y.compOf r))
    (x : (DisCob.of S : DisCob R ω) ⟶ DisCob.of DisorientedSmoothing.empty) :
    DisCob.ofSurface Y ≫ x ∈ zeroValue := by
  obtain ⟨w, rfl⟩ : ∃ w : Free.of R S ⟶ Free.of R DisorientedSmoothing.empty,
      (DisCob.classFunctor R ω).map w = x := Quot.exists_rep x
  refine ⟨(Finsupp.single (DisorientedCobordism.mk Y) 1 : Free.of R _ ⟶ Free.of R S) ≫ w,
    ((DisCob.classFunctor R ω).map_comp _ _).symm, ?_⟩
  induction w using Finsupp.induction_linear with
  | zero => exact (congrArg combinationValue Limits.comp_zero).trans (map_zero _)
  | add a b ha hb =>
    refine (congrArg combinationValue (Preadditive.comp_add _ _ _ _ _ _)).trans ?_
    exact (map_add _ _ _).trans ((congrArg₂ (· + ·) ha hb).trans (add_zero 0))
  | single g c =>
    refine (congrArg combinationValue (Free.single_comp_single ..)).trans ?_
    refine (Finsupp.linearCombination_single _ _ _).trans ?_
    induction g using Quotient.ind with | _ Z => ?_
    have h0 : cobordismValue
        ((DisorientedCobordism.mk Y).comp (DisorientedCobordism.mk Z)) = 0 := by
      refine if_neg fun h => ?_
      have h1 := h.2 ((Y.comp Z).compOf (Quot.mk _ (inl r)))
      have h2 := hr.trans ((Y.dotsOn_le_comp Z r).trans h1.le)
      exact absurd h2 (by decide)
    exact (congrArg ((1 * c) • ·) h0).trans (smul_zero _)

variable (D : Diagram.PD) (o : D.Orientation) {s : D.State}

/-- A saddle at a crossing that the first state resolves along the strands and the second against
them has the circles through the two sides of that crossing on one component. -/
theorem compOf_saddle_sides {t : D.State} {k : D.Crossing} (hs : ∀ c, ¬D.IsDisorientedAt o s c)
    (ht : D.IsDisorientedAt o t k) {C : Bool → (D.disorientedSmoothing o s).Circle}
    (hC : ∀ b, D.LiesOnPiece o s (inl (D.sideDart o k false b)) (inl (C b))) (b b' : Bool) :
    (D.saddleSurface o s t).compOf ((D.saddleSurface o s t).regionOf (inl (C b))) =
      (D.saddleSurface o s t).compOf ((D.saddleSurface o s t).regionOf (inl (C b'))) := by
  let m : EndMark (D.disorientedSmoothing o s) (D.disorientedSmoothing o t) :=
    inr (D.markEquiv o t (⟨k, ht⟩, false))
  have hreg : ∀ b, (D.saddleSurface o s t).regionOf (inl (C b)) =
      (D.saddleSurface o s t).regionOf (inr (inr ((D.saddleSurface o s t).seamOf m, b))) :=
    fun b => by
      apply (D.saddleRegionEquiv o s t).injective
      rw [Diagram.PD.saddleRegionEquiv_regionOf, Diagram.PD.saddleRegionEquiv_regionOf]
      refine Eq.trans ?_ (Diagram.PD.boundaryClass_sidePiece m b).symm
      show _ = D.cutClass o _ _
      rw [Diagram.PD.markKey_markEquiv_inr]
      exact Diagram.PD.cutClass_eq_of_liesOn (fun c h => absurd h.1 (hs c))
        (Diagram.PD.liesOn_pieceRep _) (hC b)
  rw [hreg, hreg, DisorientedSurface.compOf_side, DisorientedSurface.compOf_side]

variable [IsEmpty (D.disorientedSmoothing o s).Source] [IsEmpty (D.disorientedSmoothing o s).Sink]

open DottedDiscs

/-- Discs with one dot under all circles, then a saddle that joins two of them, have two dots
on one component. -/
theorem two_le_dotsOn [Finite (D.disorientedSmoothing o s).Circle] {t : D.State} {k : D.Crossing}
    (hs : ∀ c, ¬D.IsDisorientedAt o s c) (ht : D.IsDisorientedAt o t k)
    {C : Bool → (D.disorientedSmoothing o s).Circle}
    (hC : ∀ b, D.LiesOnPiece o s (inl (D.sideDart o k false b)) (inl (C b)))
    (hne : C false ≠ C true) :
    let Y := (cups (S := D.disorientedSmoothing o s) fun _ => 1).comp (D.saddleSurface o s t)
    2 ≤ Y.dotsOn (Y.compOf (Quot.mk _ (inl (C false)))) := by
  classical
  intro Y
  let B := cups (S := D.disorientedSmoothing o s) fun _ => 1
  let P := D.saddleSurface o s t
  have hjoin : ∀ b, (Quot.mk _ (inl (C b)) : Y.Region) = Quot.mk _ (inr (P.regionOf (inl (C b)))) :=
    fun b => Quot.sound (.inl ⟨C b, rfl, rfl⟩)
  have hsame : Y.compOf (Quot.mk _ (inl (C true))) = Y.compOf (Quot.mk _ (inl (C false))) := by
    rw [hjoin, hjoin]
    exact (B.componentComp P).injective
      (congrArg (fun c => Quot.mk _ (inr c)) (compOf_saddle_sides D o hs ht hC true false))
  refine le_of_le_of_eq ?_ (DisorientedSurface.fiberSum_fiberSum (Sum.elim B.dots P.dots)
    (Quot.mk _) Y.compOf _).symm
  rw [DisorientedSurface.fiberSum_elim]
  refine le_trans ?_ (Nat.le_add_right _ _)
  have := Fintype.ofFinite (D.disorientedSmoothing o s).Circle
  refine le_of_le_of_eq ?_ (finsum_eq_sum_of_fintype (α := (D.disorientedSmoothing o s).Circle) _).symm
  refine le_trans ?_ (Finset.sum_le_sum_of_subset (s := {C false, C true})
    (Finset.subset_univ _))
  rw [Finset.sum_pair hne]
  show 1 + 1 ≤ _
  exact (congrArg₂ (fun a b : ℕ => a + b) (if_pos rfl) (if_pos hsame)).ge

/-- **The identity of an oriented resolution is no combination of morphisms through saddles that
each join two of its circles.** -/
theorem id_ne_sum_edgeMap_comp [Finite (D.disorientedSmoothing o s).Circle]
    (hs : ∀ c, ¬D.IsDisorientedAt o s c)
    (hflip : ∀ c, s c = false → D.IsDisorientedAt o (Function.update s c true) c ∧
      ∃ C : Bool → (D.disorientedSmoothing o s).Circle, C false ≠ C true ∧
        ∀ b, D.LiesOnPiece o s (inl (D.sideDart o c false b)) (inl (C b)))
    (K : ∀ t : D.State, (DisCob.of (D.disorientedSmoothing o t) : DisCob R ω) ⟶
      DisCob.of (D.disorientedSmoothing o s)) :
    𝟙 (DisCob.of (D.disorientedSmoothing o s) : DisCob R ω) ≠
      ∑ t, D.edgeMap o R ω s t ≫ K t := by
  classical
  intro h
  let a : (DisCob.of DisorientedSmoothing.empty : DisCob R ω) ⟶
      DisCob.of (D.disorientedSmoothing o s) := DisCob.ofSurface (cups fun _ => 1)
  let b : (DisCob.of (D.disorientedSmoothing o s) : DisCob R ω) ⟶
      DisCob.of DisorientedSmoothing.empty := DisCob.ofSurface (caps fun _ => 0)
  refine notMem_zeroValue (R := R) (ω := ω) (closing (fun _ => 1) (fun _ => 0)
    (DisorientedSurface.product (D.disorientedSmoothing o s)))
    (value_product _ _ fun _ => rfl) ?_
  have hL : DisCob.ofCobordism (closing (fun _ => 1) (fun _ => 0)
      (DisorientedSurface.product (D.disorientedSmoothing o s))) =
      (a ≫ ∑ t, D.edgeMap o R ω s t ≫ K t) ≫ b := by
    rw [← h, closing, ← DisCob.ofCobordism_comp, ← DisCob.ofCobordism_comp]
    exact congrArg (fun x => (a ≫ x) ≫ b) DisCob.ofSurface_product
  rw [hL, Preadditive.comp_sum, Preadditive.sum_comp]
  refine Submodule.sum_mem _ fun t _ => ?_
  simp only [Diagram.PD.edgeMap, Preadditive.sum_comp, Preadditive.comp_sum]
  refine Submodule.sum_mem _ fun c _ => ?_
  split_ifs with hc
  · obtain ⟨hd, C, hne, hC⟩ := hflip c hc.1
    rw [← hc.2] at hd
    simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc]
    refine Submodule.smul_mem _ _ ?_
    rw [← Category.assoc]
    have hY : a ≫ DisCob.ofSurface (D.saddleSurface o s t) =
        DisCob.ofSurface ((cups fun _ => 1).comp (D.saddleSurface o s t)) :=
      DisCob.ofCobordism_comp _ _
    rw [hY]
    exact comp_mem_zeroValue _ _ (two_le_dotsOn D o hs hd hC hne) _
  · simp only [Limits.zero_comp, Limits.comp_zero]
    exact Submodule.zero_mem _

end MergeValue

end ClarkMorrisonWalker
