/-
The components of a glued surface.
-/
import Canon.ClarkMorrisonWalker.StateSurface
import Canon.Lemmas.ClarkMorrisonWalker.Components

/-!
# The components of a glued surface

A component of the lower surface that does not meet the middle smoothing is one of the glued
surface, with the same Euler characteristic.  What the lower surface joins to a piece of the middle
smoothing, and the upper surface from there on, is joined by the glued surface.

## Main results

* `DisorientedSurface.componentEuler_comp_of_alone`.
* `DisorientedSurface.compOf_comp_eq`.
-/

namespace ClarkMorrisonWalker.DisorientedSurface

open Sum

variable {S T U : DisorientedSmoothing} (f : DisorientedSurface S T) (g : DisorientedSurface T U)

/-- The component of the glued surface on a component of the lower one. -/
noncomputable def glueComponent (k : f.Component) : (f.comp g).Component :=
  (f.componentComp g).symm (Quot.mk _ (inl k))

/-- The component at a piece of the middle smoothing is the one at its circle. -/
theorem compOf_endPiece_inr (m : Piece T) : ∃ e, f.upperComp e =
      f.compOf (f.regionOf (endPiece f.seamOf (inr m))) ∧
    g.lowerComp e = g.compOf (g.regionOf (endPiece g.seamOf (inl m))) := by
  rcases m with c | x
  · exact ⟨Quot.mk _ (inl c), rfl, rfl⟩
  · exact ⟨Quot.mk _ (inr (inl x.1)), (f.compOf_side _ x.2).symm, (g.compOf_side _ x.2).symm⟩

/-- **The glued surface joins** what the lower surface joins to a middle piece and the upper surface
joins to it. -/
theorem compOf_comp_eq {a : Piece S} {m : Piece T} {b : Piece U}
    (hf : f.compOf (f.regionOf (endPiece f.seamOf (inl a))) =
      f.compOf (f.regionOf (endPiece f.seamOf (inr m))))
    (hg : g.compOf (g.regionOf (endPiece g.seamOf (inl m))) =
      g.compOf (g.regionOf (endPiece g.seamOf (inr b)))) :
    (f.comp g).compOf ((f.comp g).regionOf (endPiece (f.comp g).seamOf (inl a))) =
      (f.comp g).compOf ((f.comp g).regionOf (endPiece (f.comp g).seamOf (inr b))) := by
  apply (f.componentComp g).injective
  have ha : f.componentComp g ((f.comp g).compOf
      ((f.comp g).regionOf (endPiece (f.comp g).seamOf (inl a)))) =
        Quot.mk _ (inl (f.compOf (f.regionOf (endPiece f.seamOf (inl a))))) := by
    rcases a with c | x <;> rfl
  have hb : f.componentComp g ((f.comp g).compOf
      ((f.comp g).regionOf (endPiece (f.comp g).seamOf (inr b)))) =
        Quot.mk _ (inr (g.compOf (g.regionOf (endPiece g.seamOf (inr b))))) := by
    rcases b with c | x <;> rfl
  obtain ⟨e, he, he'⟩ := f.compOf_endPiece_inr g m
  rw [ha, hb, hf, ← hg]
  exact Quot.sound ⟨e, congrArg inl he.symm, congrArg inr he'.symm⟩

section Alone

variable {f} {k : f.Component} (hk : ∀ e, f.upperComp e ≠ k)

include hk

/-- A region of a component that misses the middle smoothing is glued to nothing. -/
theorem mk_eq_mk_inl_iff {r : f.Region} (hr : f.compOf r = k) (x : f.Region ⊕ g.Region) :
    Quot.mk (f.RegionJoined g) x = Quot.mk _ (inl r) ↔ x = inl r := by
  refine ⟨fun e => ?_, fun e => congrArg _ e⟩
  have key : ∀ u v, Relation.EqvGen (f.RegionJoined g) u v → (u = inl r ↔ v = inl r) := by
    intro u v h
    induction h with
    | rel u v h =>
      rcases h with ⟨c, rfl, rfl⟩ | ⟨m, i, rfl, rfl⟩
      · exact iff_of_false (fun e => hk (Quot.mk _ (inl c))
          ((congrArg f.compOf (inl_injective e)).trans hr)) inr_ne_inl
      · exact iff_of_false (fun e => hk (Quot.mk _ (inr m)) ((f.compOf_side _ i).symm.trans
          ((congrArg f.compOf (inl_injective e)).trans hr))) inr_ne_inl
    | refl u => rfl
    | symm u v _ ih => exact ih.symm
    | trans u v w _ _ ih ih' => exact ih.trans ih'
  exact (key _ _ (Quot.eqvGen_exact e)).2 rfl

/-- The component of the glued surface on one that misses the middle smoothing has nothing else on
it. -/
theorem componentComp_eq_iff (x : f.Component ⊕ g.Component) :
    Quot.mk (f.ComponentJoined g) x = Quot.mk _ (inl k) ↔ x = inl k := by
  refine ⟨fun e => ?_, fun e => congrArg _ e⟩
  have key : ∀ u v, Relation.EqvGen (f.ComponentJoined g) u v → (u = inl k ↔ v = inl k) := by
    intro u v h
    induction h with
    | rel u v h =>
      obtain ⟨e, rfl, rfl⟩ := h
      exact iff_of_false (fun e' => hk e (inl_injective e')) inr_ne_inl
    | refl u => rfl
    | symm u v _ ih => exact ih.symm
    | trans u v w _ _ ih ih' => exact ih.trans ih'
  exact (key _ _ (Quot.eqvGen_exact e)).2 rfl

/-- **A component that misses the middle smoothing keeps its Euler characteristic.** -/
theorem componentEuler_comp_of_alone :
    (f.comp g).componentEuler (f.glueComponent g k) = f.componentEuler k := by
  have hC : ∀ x : f.Region ⊕ g.Region, (f.comp g).compOf (Quot.mk _ x) = f.glueComponent g k ↔
      Sum.map f.compOf g.compOf x = inl k := fun x =>
    ((f.componentComp g).eq_symm_apply).trans (componentComp_eq_iff g hk _)
  let e : {r // f.compOf r = k} ≃ {C // (f.comp g).compOf C = f.glueComponent g k} :=
    Equiv.ofBijective (fun r => ⟨Quot.mk _ (inl r.1), (hC _).2 (congrArg inl r.2)⟩)
      ⟨fun r r' h => Subtype.ext (inl_injective
        ((mk_eq_mk_inl_iff g hk r'.2 _).1 (congrArg Subtype.val h))), by
        rintro ⟨C, h⟩
        induction C using Quot.ind with
        | mk x =>
          rcases x with r | r
          · exact ⟨⟨r, inl_injective ((hC _).1 h)⟩, rfl⟩
          · exact absurd ((hC _).1 h) inr_ne_inl⟩
  have he : ∀ r, (f.comp g).euler (e r).1 = f.euler r.1 := by
    rintro ⟨r, hr⟩
    show fiberSum (Sum.elim f.euler g.euler) (Quot.mk _) (Quot.mk _ (inl r)) -
      fiberSum (fun _ => (1 : ℤ)) (f.middleRegion g) (Quot.mk _ (inl r)) = _
    have h₁ : fiberSum (Sum.elim f.euler g.euler) (Quot.mk (f.RegionJoined g))
        (Quot.mk _ (inl r)) = f.euler r := by
      rw [fiberSum, finsum_eq_single _ (inl r) fun x hx =>
        if_neg fun h => hx ((mk_eq_mk_inl_iff g hk hr x).1 h)]
      exact if_pos rfl
    have h₂ : fiberSum (fun _ => (1 : ℤ)) (f.middleRegion g) (Quot.mk _ (inl r)) = 0 := by
      refine finsum_eq_zero_of_forall_eq_zero fun x => if_neg fun h => ?_
      have h' := (mk_eq_mk_inl_iff g hk hr _).1 h
      exact hk (Quot.mk _ (inr (inl x.1))) ((f.compOf_side _ x.2).symm.trans
        ((congrArg f.compOf (inl_injective h')).trans hr))
    rw [h₁, h₂, sub_zero]
  have hm : ∀ m : S.Mark, (f.comp g).seamComp ((f.comp g).seamOf (inl m)) = f.glueComponent g k ↔
      f.seamComp (f.seamOf (inl m)) = k := fun m =>
    (hC (inl (f.regionOf (inr (inr (f.seamOf (inl m), true)))))).trans inl_injective.eq_iff
  have hm' : ∀ m : U.Mark, (f.comp g).seamComp ((f.comp g).seamOf (inr m)) ≠ f.glueComponent g k :=
    fun m h => absurd ((hC (inr (g.regionOf (inr (inr (g.seamOf (inr m), true)))))).1 h) inr_ne_inl
  have hcard : Nat.card {m : EndMark S U // m.isEntry = true ∧
        (f.comp g).seamComp ((f.comp g).seamOf m) = f.glueComponent g k} =
      Nat.card {m : EndMark S T // m.isEntry = true ∧ f.seamComp (f.seamOf m) = k} := by
    refine Nat.card_congr
      { toFun := fun m => match m with
          | ⟨inl m, h⟩ => ⟨inl m, h.1, (hm m).1 h.2⟩
          | ⟨inr m, h⟩ => absurd h.2 (hm' m)
        invFun := fun m => match m with
          | ⟨inl m, h⟩ => ⟨inl m, h.1, (hm m).2 h.2⟩
          | ⟨inr m, h⟩ => absurd h.2 (hk (Quot.mk _ (inr m)))
        left_inv := ?_
        right_inv := ?_ }
    · rintro ⟨m | m, h⟩
      exacts [rfl, absurd h.2 (hm' m)]
    · rintro ⟨m | m, h⟩
      exacts [rfl, absurd h.2 (hk (Quot.mk _ (inr m)))]
  rw [componentEuler, componentEuler, hcard, ← finsum_comp_equiv e]
  exact congrArg (· - _) (finsum_congr he)

end Alone

end ClarkMorrisonWalker.DisorientedSurface
