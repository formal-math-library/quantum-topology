/-
Disoriented surfaces carried along isomorphisms of their ends.
-/
import Canon.ClarkMorrisonWalker.Composition
import Canon.ClarkMorrisonWalker.StateSurface

/-!
# Surfaces carried along isomorphisms of the ends

An isomorphism of disoriented smoothings renames circles, sources and sinks and keeps the
intervals.  A surface is carried along two of them by renaming the pieces of its boundary;
this commutes with gluing and carries a surface of seams and joins to that of the renamed seams
and joins.

## Main definitions and results

* `ClarkMorrisonWalker.SmoothingIso`, `ClarkMorrisonWalker.DisorientedSurface.carry`;
* `ClarkMorrisonWalker.DisorientedSurface.carry_comp_carry`;
* `ClarkMorrisonWalker.DisorientedSurface.ofJoins_isHomeomorphic_carry`.
-/

namespace ClarkMorrisonWalker

open Function Sum

/-- An isomorphism of disoriented smoothings: bijections of circles, sources and sinks under
which the intervals correspond. -/
structure SmoothingIso (S S' : DisorientedSmoothing) where
  /-- The bijection of circles. -/
  circle : S.Circle ≃ S'.Circle
  /-- The bijection of sources. -/
  source : S.Source ≃ S'.Source
  /-- The bijection of sinks. -/
  sink : S.Sink ≃ S'.Sink
  interval_source : ∀ s b, S'.interval (source s, b) = Prod.map sink id (S.interval (s, b))

namespace SmoothingIso

variable {S S' T T' : DisorientedSmoothing}

/-- The isomorphism that changes nothing. -/
def refl (S : DisorientedSmoothing) : SmoothingIso S S :=
  ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ _ => rfl⟩

variable (σ : SmoothingIso S S') (τ : SmoothingIso T T')

/-- The bijection of marks. -/
def mark : S.Mark ≃ S'.Mark := σ.source.sumCongr σ.sink

/-- The bijection of the marks at both ends. -/
def endMark : EndMark S T ≃ EndMark S' T' := σ.mark.sumCongr τ.mark

/-- The bijection of pieces. -/
def piece : Piece S ≃ Piece S' := σ.circle.sumCongr (σ.source.prodCongr (Equiv.refl _))

/-- The bijection of pieces of boundary. -/
def boundary (Z : Type) : BoundaryPiece S T Z ≃ BoundaryPiece S' T' Z :=
  σ.circle.sumCongr (τ.circle.sumCongr (Equiv.refl _))

@[simp] theorem isEntry_endMark (m : EndMark S T) : (σ.endMark τ m).isEntry = m.isEntry := by
  rcases m with (s | t) | (s | t) <;> rfl

@[simp] theorem endMark_symm_endMark (m : EndMark S T) : (σ.endMark τ).symm (σ.endMark τ m) = m :=
  (σ.endMark τ).symm_apply_apply m

theorem boundary_sidePiece {Z : Type} (seamOf : EndMark S T → Z) (m : EndMark S T) (b : Bool) :
    σ.boundary τ Z (sidePiece seamOf m b) =
      sidePiece (seamOf ∘ (σ.endMark τ).symm) (σ.endMark τ m) b := by
  simp only [boundary, sidePiece, Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply,
    Function.comp_apply, endMark_symm_endMark]

/-- Intervals lead between corresponding pieces of boundary. -/
theorem intervalStep_iff {Z : Type} (seamOf : EndMark S T → Z) (p q : BoundaryPiece S T Z) :
    IntervalStep (seamOf ∘ (σ.endMark τ).symm) (σ.boundary τ Z p) (σ.boundary τ Z q) ↔
      IntervalStep seamOf p q := by
  have hside := σ.boundary_sidePiece τ seamOf
  have hl : ∀ s b, (inl (inl (σ.source s)) : EndMark S' T') = σ.endMark τ (inl (inl s)) ∧
      (inl (inr (S'.interval (σ.source s, b)).1) : EndMark S' T') =
        σ.endMark τ (inl (inr (S.interval (s, b)).1)) ∧
      (S'.interval (σ.source s, b)).2 = (S.interval (s, b)).2 := fun s b => by
    rw [σ.interval_source]; exact ⟨rfl, rfl, rfl⟩
  have hr : ∀ s b, (inr (inl (τ.source s)) : EndMark S' T') = σ.endMark τ (inr (inl s)) ∧
      (inr (inr (T'.interval (τ.source s, b)).1) : EndMark S' T') =
        σ.endMark τ (inr (inr (T.interval (s, b)).1)) ∧
      (T'.interval (τ.source s, b)).2 = (T.interval (s, b)).2 := fun s b => by
    rw [τ.interval_source]; exact ⟨rfl, rfl, rfl⟩
  constructor
  · rintro (⟨⟨s, b⟩, hp, hq⟩ | ⟨⟨s, b⟩, hp, hq⟩)
    · obtain ⟨s, rfl⟩ := σ.source.surjective s
      obtain ⟨h₁, h₂, h₃⟩ := hl s b
      dsimp only at hp hq
      rw [h₁, ← hside] at hp
      rw [h₂, h₃, ← hside] at hq
      exact .inl ⟨(s, b), (σ.boundary τ Z).injective hp, (σ.boundary τ Z).injective hq⟩
    · obtain ⟨s, rfl⟩ := τ.source.surjective s
      obtain ⟨h₁, h₂, h₃⟩ := hr s b
      dsimp only at hp hq
      rw [h₁, ← hside] at hp
      rw [h₂, h₃, ← hside] at hq
      exact .inr ⟨(s, b), (σ.boundary τ Z).injective hp, (σ.boundary τ Z).injective hq⟩
  · rintro (⟨⟨s, b⟩, rfl, rfl⟩ | ⟨⟨s, b⟩, rfl, rfl⟩)
    · obtain ⟨h₁, h₂, h₃⟩ := hl s b
      exact .inl ⟨(σ.source s, b), by rw [hside, h₁],
        by rw [hside, h₂, h₃]⟩
    · obtain ⟨h₁, h₂, h₃⟩ := hr s b
      exact .inr ⟨(τ.source s, b), by rw [hside, h₁],
        by rw [hside, h₂, h₃]⟩

/-- Boundary curves correspond. -/
theorem natCard_boundaryCurve {Z R : Type} (seamOf : EndMark S T → Z)
    (regionOf : BoundaryPiece S T Z → R) (r : R) :
    Nat.card (BoundaryCurveOf (seamOf ∘ (σ.endMark τ).symm)
      (regionOf ∘ (σ.boundary τ Z).symm) r) = Nat.card (BoundaryCurveOf seamOf regionOf r) :=
  Nat.card_congr (Quot.congr ((σ.boundary τ Z).subtypeEquiv fun p => by simp)
    fun p q => (σ.intervalStep_iff τ seamOf p.1 q.1).symm).symm

end SmoothingIso

/-- A pairing that corresponds to a pairing by seams is one. -/
theorem IsSeamPairing.transport {S S' T T' : DisorientedSmoothing}
    {mate : EndMark S T → EndMark S T} {mate' : EndMark S' T' → EndMark S' T'}
    (h : IsSeamPairing mate) (σ : SmoothingIso S S') (τ : SmoothingIso T T')
    (hm : ∀ m, mate' (σ.endMark τ m) = σ.endMark τ (mate m)) : IsSeamPairing mate' := by
  refine ⟨fun m => ?_, fun m => ?_⟩ <;> obtain ⟨m, rfl⟩ := (σ.endMark τ).surjective m
  · rw [hm, hm, h.1 m]
  · rw [hm, σ.isEntry_endMark, σ.isEntry_endMark, h.2]

namespace DisorientedSurface

variable {S S' T T' U U' : DisorientedSmoothing}

/-- A surface carried along isomorphisms of its two ends. -/
def carry (Y : DisorientedSurface S T) (σ : SmoothingIso S S') (τ : SmoothingIso T T') :
    DisorientedSurface S' T' where
  Seam := Y.Seam
  Region := Y.Region
  seamOf := Y.seamOf ∘ (σ.endMark τ).symm
  regionOf := Y.regionOf ∘ (σ.boundary τ Y.Seam).symm
  regionOf_step p q h := Y.regionOf_step _ _ ((σ.intervalStep_iff τ Y.seamOf _ _).1 (by
    rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply]))
  euler := Y.euler
  dots := Y.dots
  seam_ends z := by
    rcases Y.seam_ends z with h | ⟨a, b, ha, hb, h⟩
    · exact .inl fun m => h _
    · refine .inr ⟨σ.endMark τ a, σ.endMark τ b, by rwa [σ.isEntry_endMark],
        by rwa [σ.isEntry_endMark], fun m => (h _).trans (or_congr ?_ ?_)⟩ <;>
        exact Equiv.symm_apply_eq _
  exists_genus r := by
    obtain ⟨g, hg⟩ := Y.exists_genus r
    exact ⟨g, by rw [σ.natCard_boundaryCurve τ]; exact hg⟩

/-- Carrying respects homeomorphism. -/
theorem IsHomeomorphic.carry {Y Z : DisorientedSurface S T} (h : Y.IsHomeomorphic Z)
    (σ : SmoothingIso S S') (τ : SmoothingIso T T') :
    (Y.carry σ τ).IsHomeomorphic (Z.carry σ τ) := by
  obtain ⟨eZ, eR, hz, hp, he, hd⟩ := h
  refine ⟨eZ, eR, fun m => hz _, fun p => (hp _).trans ?_, he, hd⟩
  rcases p with c | c | ⟨z, b⟩ <;> rfl

/-- Along isomorphisms that change nothing a surface stays the same. -/
theorem carry_refl (Y : DisorientedSurface S T) :
    (Y.carry (SmoothingIso.refl S) (SmoothingIso.refl T)).IsHomeomorphic Y := by
  refine ⟨Equiv.refl _, Equiv.refl _, fun m => ?_, fun p => ?_, fun _ => rfl, fun _ => rfl⟩
  · rcases m with (s | t) | (s | t) <;> rfl
  · rcases p with c | c | ⟨z, b⟩ <;> rfl

/-- **Carried surfaces glue to the glued surface carried.** -/
theorem carry_comp_carry (f : DisorientedSurface S T) (g : DisorientedSurface T U)
    (α : SmoothingIso S S') (β : SmoothingIso T T') (γ : SmoothingIso U U') :
    ((f.carry α β).comp (g.carry β γ)).IsHomeomorphic ((f.comp g).carry α γ) := by
  have hz : ∀ a b, (f.carry α β).SeamJoined (g.carry β γ) a b ↔ f.SeamJoined g a b := by
    intro a b
    refine β.mark.symm.exists_congr fun m => and_congr Iff.rfl Iff.rfl
  have hr : ∀ a b, (f.carry α β).RegionJoined (g.carry β γ) a b ↔ f.RegionJoined g a b := by
    intro a b
    refine or_congr (β.circle.symm.exists_congr fun c => Iff.rfl)
      (β.mark.symm.exists_congr fun m => exists_congr fun i => Iff.rfl)
  let eZ : Quot ((f.carry α β).SeamJoined (g.carry β γ)) ≃ Quot (f.SeamJoined g) :=
    Quot.congrRight hz
  let eR : Quot ((f.carry α β).RegionJoined (g.carry β γ)) ≃ Quot (f.RegionJoined g) :=
    Quot.congrRight hr
  refine ⟨eZ, eR, ?_, ?_, fun C => ?_, fun C => ?_⟩
  · rintro (m | m) <;> rfl
  · rintro (c | c | ⟨z, i⟩)
    · rfl
    · rfl
    · induction z using Quot.ind with
      | mk z => rcases z with z | z <;> rfl
  · show fiberSum (Sum.elim f.euler g.euler) (Quot.mk _) (eR C) -
      fiberSum (fun _ => (1 : ℤ)) (f.middleRegion g) (eR C) = _
    rw [← fiberSum_equiv (Equiv.refl _) eR (Sum.elim f.euler g.euler) (Quot.mk _) (Quot.mk _)
        (fun _ => rfl) C,
      ← fiberSum_equiv (β.source.symm.prodCongr (Equiv.refl Bool)) eR (fun _ => (1 : ℤ))
        (f.middleRegion g) ((f.carry α β).middleRegion (g.carry β γ)) (fun _ => rfl) C]
    rfl
  · show fiberSum (Sum.elim f.dots g.dots) (Quot.mk _) (eR C) = _
    rw [← fiberSum_equiv (Equiv.refl _) eR (Sum.elim f.dots g.dots) (Quot.mk _) (Quot.mk _)
        (fun _ => rfl) C]
    rfl

variable {mate : EndMark S T → EndMark S T} {mate' : EndMark S' T' → EndMark S' T'}
  {join : Piece S ⊕ Piece T → Piece S ⊕ Piece T → Prop}
  {join' : Piece S' ⊕ Piece T' → Piece S' ⊕ Piece T' → Prop}

/-- **The surface of renamed seams and joins** is the surface of the seams and joins, carried. -/
theorem ofJoins_isHomeomorphic_carry (h : IsSeamPairing mate) (h' : IsSeamPairing mate')
    (σ : SmoothingIso S S') (τ : SmoothingIso T T')
    (hm : ∀ m, mate' (σ.endMark τ m) = σ.endMark τ (mate m))
    (hj : ∀ a b, join' (Sum.map σ.piece τ.piece a) (Sum.map σ.piece τ.piece b) ↔ join a b) :
    (ofJoins h' join').IsHomeomorphic ((ofJoins h join).carry σ τ) := by
  let eZ : PairingSeam S T ≃ PairingSeam S' T' :=
    (σ.endMark τ).subtypeEquiv fun m => by rw [σ.isEntry_endMark]
  have hs : ∀ m, h'.seamOf (σ.endMark τ m) = eZ (h.seamOf m) := fun m => by
    refine (h'.seamOf_eq_iff _ _).2 ?_
    rcases (h.seamOf_eq_iff m _).1 rfl with e | e
    · exact .inl (congrArg (σ.endMark τ) e)
    · exact .inr ((congrArg (σ.endMark τ) e).trans (hm _).symm)
  let P : BoundaryPiece S T (PairingSeam S T) ≃ BoundaryPiece S' T' (PairingSeam S' T') :=
    (σ.boundary τ _).trans
      ((Equiv.refl _).sumCongr ((Equiv.refl _).sumCongr (eZ.prodCongr (Equiv.refl _))))
  have hside : ∀ m b, P (sidePiece h.seamOf m b) = sidePiece h'.seamOf (σ.endMark τ m) b :=
    fun m b => congrArg (fun z => inr (inr (z, b))) (hs m).symm
  have hi : ∀ p q, IntervalStep h.seamOf p q ↔ IntervalStep h'.seamOf (P p) (P q) := by
    intro p q
    rw [← σ.intervalStep_iff τ h.seamOf]
    let F : BoundaryPiece S' T' (PairingSeam S T) ≃ BoundaryPiece S' T' (PairingSeam S' T') :=
      (Equiv.refl _).sumCongr ((Equiv.refl _).sumCongr (eZ.prodCongr (Equiv.refl _)))
    have hF : ∀ x m b, x = sidePiece (h.seamOf ∘ (σ.endMark τ).symm) m b ↔
        F x = sidePiece h'.seamOf m b := fun x m b => by
      obtain ⟨m, rfl⟩ := (σ.endMark τ).surjective m
      rw [← F.injective.eq_iff]
      refine Eq.congr_right ?_
      show F (inr (inr (h.seamOf ((σ.endMark τ).symm (σ.endMark τ m)), b))) = _
      rw [σ.endMark_symm_endMark]
      exact congrArg (fun z => inr (inr (z, b))) (hs m).symm
    show IntervalStep _ _ _ ↔ IntervalStep _ (F (σ.boundary τ _ p)) (F (σ.boundary τ _ q))
    unfold IntervalStep
    simp only [hF]
  have hP : ∀ a, endPiece h'.seamOf (Sum.map σ.piece τ.piece a) = P (endPiece h.seamOf a) := by
    rintro ((c | x) | (c | x))
    · rfl
    · exact (hside (inl (inl x.1)) x.2).symm
    · rfl
    · exact (hside (inr (inl x.1)) x.2).symm
  have hstep : ∀ p q, JoinStep h.seamOf join p q ↔ JoinStep h'.seamOf join' (P p) (P q) := by
    intro p q
    refine or_congr (hi p q) ⟨?_, ?_⟩
    · rintro ⟨a, b, hab, rfl, rfl⟩
      exact ⟨_, _, (hj a b).2 hab, hP a, hP b⟩
    · rintro ⟨a', b', hab, ha, hb⟩
      obtain ⟨a, rfl⟩ := (σ.piece.sumCongr τ.piece).surjective a'
      obtain ⟨b, rfl⟩ := (σ.piece.sumCongr τ.piece).surjective b'
      exact ⟨a, b, (hj a b).1 hab, P.injective ((hP a).symm.trans ha),
        P.injective ((hP b).symm.trans hb)⟩
  let eR : Quot (JoinStep h.seamOf join) ≃ Quot (JoinStep h'.seamOf join') := Quot.congr P hstep
  refine IsHomeomorphic.symm ⟨eZ, eR, fun m => ?_, fun p => ?_, fun r => ?_, fun _ => rfl⟩
  · obtain ⟨m, rfl⟩ := (σ.endMark τ).surjective m
    show eZ (h.seamOf ((σ.endMark τ).symm (σ.endMark τ m))) = _
    rw [σ.endMark_symm_endMark]
    exact (hs m).symm
  · obtain ⟨p, rfl⟩ := (σ.boundary τ _).surjective p
    refine congrArg (Quot.mk _)
      ((congrArg P ((σ.boundary τ (PairingSeam S T)).symm_apply_apply p)).trans ?_)
    rcases p with c | c | ⟨z, b⟩ <;> rfl
  · refine congrArg (fun n : ℕ => (2 : ℤ) - n) (Nat.card_congr ?_).symm
    exact Quot.congr (P.subtypeEquiv fun p => (eR.injective.eq_iff (b := r)).symm)
      fun p q => hi p.1 q.1

end DisorientedSurface

end ClarkMorrisonWalker
