/-
Reordering the crossings of a diagram gives isomorphic complexes.
-/
import Canon.ClarkMorrisonWalker.StepMap
import Canon.Lemmas.BarNatan.RelabelOfMap
import Canon.Lemmas.BarNatan.Union.StepRelabel
import Canon.Lemmas.ClarkMorrisonWalker.EntryHomotopy
import Canon.Lemmas.ClarkMorrisonWalker.RelabelChainMap
import Canon.Lemmas.ClarkMorrisonWalker.RelabelComposite
import Canon.Lemmas.ClarkMorrisonWalker.SaddleSelf

/-!
# Reorderings are isomorphisms

A reordering of the crossings of a link diagram has exactly one chain map between the disoriented
complexes, and this map is an isomorphism. So a move between diagrams whose crossings have any
orders has the maps of the move whose crossings come first, composed with an isomorphism before and
an isomorphism after it.

## Main results

* `FurtherNotions.ClarkMorrisonWalker.Reordering.exists_iso`: the map of a reordering.
* `FurtherNotions.ClarkMorrisonWalker.OrderedMove.exists_iso_between`: the maps of a move for other
  orders.
-/

open BarNatan CategoryTheory ClarkMorrisonWalker

namespace FurtherNotions.ClarkMorrisonWalker

variable {R : Type} [CommRing R] {ω : Rˣ} {X Y : OrientedTangleDiagram []}
  {e : Fin X.numCrossings ≃ Fin Y.numCrossings} {r : Fin X.numCrossings → Fin 4}
  {π : Fin X.arcs.loops ≃ Fin Y.arcs.loops}

/-- A relabelling has one entry between two states. -/
theorem eq_of_isRelabelEntry {a a'} {x y : stateObject R ω X a ⟶ stateObject R ω Y a'}
    (hx : IsRelabelEntry e r π a a' x) (hy : IsRelabelEntry e r π a a' y) : x = y := by
  rcases hx.2 with ⟨ha, _, rfl⟩ | ⟨ha, rfl⟩ <;> rcases hy.2 with ⟨ha', _, rfl⟩ | ⟨ha', rfl⟩
  exacts [rfl, absurd ha ha', absurd ha' ha, rfl]

/-- A relabelling and its inverse have one sign. -/
theorem relabelSign_mul_relabelSign_symm (h : X.IsRelabelling Y e r π)
    (a : Fin X.numCrossings → Bool) :
    relabelSign e a * relabelSign (X := Y) (Y := X) e.symm ((relabelRenaming h).state a) = 1 := by
  have hs : relabelSign (X := Y) (Y := X) e.symm ((relabelRenaming h).state a) =
      cubeInvSign (LinearOrder.lift' e e.injective) inferInstance
        fun c => decide (IsDisoriented X a c) := by
    refine (cubeInvSign_comp_equiv e _ _ _).symm.trans (congrArg ((-1 : ℤ) ^ Set.ncard ·) ?_)
    ext p
    have hd : ∀ c, IsDisoriented Y ((relabelRenaming h).state a) (e c) ↔ IsDisoriented X a c :=
      (relabelRenaming h).isDisorientedAt_crossing a
    simp only [Set.mem_ofPred_eq, Function.comp_apply, decide_eq_true_eq, hd]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
    exact iff_of_eq (congrArg₂ (fun x y : Fin X.numCrossings => x < y)
      (e.symm_apply_apply p.2) (e.symm_apply_apply p.1))
  rw [hs, relabelSign, cubeInvSign_mul_cubeInvSign, cubeInvSign_self]

/-- Chain maps with the entries of a relabelling are equal. -/
theorem hom_eq_of_isRelabelEntry {φ ψ : recordComplex R ω X ⟶ recordComplex R ω Y}
    (hφ : ∀ a a', IsRelabelEntry e r π a a' (chainEntry φ a a'))
    (hψ : ∀ a a', IsRelabelEntry e r π a a' (chainEntry ψ a a')) : φ = ψ := by
  ext i s t
  rw [← chainEntry_eq_f φ s t, ← chainEntry_eq_f ψ s t]
  exact eq_of_isRelabelEntry (hφ _ _) (hψ _ _)

/-- Keeping the order of the crossings has the sign one. -/
theorem relabelSign_refl (a : Fin X.numCrossings → Bool) :
    relabelSign (X := X) (Y := X) (Equiv.refl _) a = 1 := by
  have h : cubeInv inferInstance (LinearOrder.lift' _ (Equiv.refl (Fin X.numCrossings)).injective)
      (fun c => decide (IsDisoriented X a c)) = 0 :=
    (Set.ncard_eq_zero (Set.toFinite _)).2
      (Set.eq_empty_of_forall_notMem fun _ hp => lt_asymm hp.2.2.1 hp.2.2.2)
  rw [relabelSign, cubeInvSign, h, pow_zero]

/-- The identity has the entries of the relabelling that keeps every name. -/
theorem isRelabelEntry_id {r : Fin X.numCrossings → Fin 4} (hr : ∀ c, r c = 0)
    (h : X.IsRelabelling X (Equiv.refl _) r (Equiv.refl _)) (a a' : Fin X.numCrossings → Bool) :
    IsRelabelEntry (Equiv.refl _) r (Equiv.refl _) a a'
      (chainEntry (𝟙 (recordComplex R ω X)) a a') := by
  obtain rfl : r = fun _ => 0 := funext hr
  refine ⟨h, ?_⟩
  by_cases ha : a' = a
  · subst ha
    have hd (d : X.toCode.1.Dart) : (relabelRenaming h).dart d = d := Prod.ext rfl (add_zero d.2)
    have hC (C : X.toCode.1.Circle a') : (relabelRenaming h).circleMap a' C = C := by
      rcases X.toCode.1.exists_eq_dartCircle_or_eq_loopCircle a' C with ⟨d, rfl⟩ | ⟨l, rfl⟩
      · exact ((relabelRenaming h).circleMap_dartCircle a' d).trans
          (congrArg (X.toCode.1.dartCircle a') (hd d))
      · rfl
    have hσ : (relabelRenaming h).smoothingIso a' = SmoothingIso.refl _ :=
      SmoothingIso.ext' (Equiv.ext fun C => Subtype.ext (hC C.1)) (Equiv.ext fun _ => rfl)
        (Equiv.ext fun _ => rfl)
    refine .inl ⟨fun _ => rfl, isSeamPairing_relabelMate h a', ?_⟩
    rw [chainEntry_id_self, relabelSign_refl, Int.cast_one, one_smul]
    refine (Diagram.PD.SaddleSelf.ofSurface_saddleSurface_self _ _ _).symm.trans
      (congrArg DisCob.ofCobordism (Quotient.sound ?_))
    have := relabelSurface_carry h a' (isSeamPairing_relabelMate h a')
    rw [hσ] at this
    exact (this.trans (DisorientedSurface.carry_refl _)).symm
  · exact .inr ⟨fun hc => ha (funext hc), chainEntry_id_of_ne (Ne.symm ha)⟩

/-- Only the identity has the entries of the relabelling that keeps every name. -/
theorem eq_id_of_isRelabelEntry {e : Equiv.Perm (Fin X.numCrossings)}
    {r : Fin X.numCrossings → Fin 4} {π : Equiv.Perm (Fin X.arcs.loops)} (he : e = Equiv.refl _)
    (hr : ∀ c, r c = 0) (hπ : π = Equiv.refl _) {φ : recordComplex R ω X ⟶ recordComplex R ω X}
    (hφ : ∀ a a', IsRelabelEntry e r π a a' (chainEntry φ a a')) : φ = 𝟙 _ := by
  subst he hπ
  exact hom_eq_of_isRelabelEntry hφ (isRelabelEntry_id hr (hφ (fun _ => false) fun _ => false).1)

/-- A relabelling followed by its inverse is the identity of the complex. -/
theorem comp_eq_id_of_isRelabelEntry (h : X.IsRelabelling Y e r π)
    {φ : recordComplex R ω X ⟶ recordComplex R ω Y} {ψ : recordComplex R ω Y ⟶ recordComplex R ω X}
    (hφ : ∀ a a', IsRelabelEntry e r π a a' (chainEntry φ a a'))
    (hψ : ∀ a a', IsRelabelEntry e.symm (fun c => -r (e.symm c)) π.symm a a' (chainEntry ψ a a')) :
    φ ≫ ψ = 𝟙 _ := by
  refine eq_id_of_isRelabelEntry e.self_trans_symm (fun c => ?_) π.self_trans_symm
    (isRelabelEntry_comp h h.symm (isRelabelling_trans h h.symm) hφ hψ fun a => ?_)
  · rw [e.symm_apply_apply, add_neg_cancel]
  · rw [relabelSign_mul_relabelSign_symm h, e.self_trans_symm, relabelSign_refl]

/-- **A reordering of the crossings is an isomorphism**: its one chain map between the disoriented
complexes is invertible. -/
theorem Reordering.exists_iso (ρ : Reordering X Y) :
    ∃ e : recordComplex R ω X ≅ recordComplex R ω Y,
      ∀ {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
        (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
        (T : ∀ j, OrientedTangleDiagram (ss j)) (φ : recordComplex R ω X ⟶ recordComplex R ω Y),
        IsActMap T (.reordering ρ : OrderedMove D T X Y) φ ↔ φ = e.hom := by
  have h := ρ.isRelabelling
  obtain ⟨φ, hφ⟩ := exists_relabelHom (R := R) (ω := ω) h
  obtain ⟨ψ, hψ⟩ := exists_relabelHom (R := R) (ω := ω) h.symm
  obtain ⟨φ', hφ'⟩ := exists_relabelHom (R := R) (ω := ω) h.symm.symm
  have h₁ := comp_eq_id_of_isRelabelEntry h hφ hψ
  have h₂ := comp_eq_id_of_isRelabelEntry h.symm hψ hφ'
  have h₃ : φ' = φ := by rw [← Category.id_comp φ', ← h₁, Category.assoc, h₂, Category.comp_id]
  refine ⟨⟨φ, ψ, h₁, h₃ ▸ h₂⟩, fun D T χ => ⟨fun hχ => ?_, fun hχ i s t => ?_⟩⟩
  · ext i s t
    rw [← chainEntry_eq_f φ s t]
    exact eq_of_isRelabelEntry (hχ i s t) (hφ _ _)
  · rw [hχ, ← chainEntry_eq_f φ s t]
    exact hφ s.1 t.1

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) []}
  {T : ∀ j, OrientedTangleDiagram (ss j)} {L L' : OrientedTangleDiagram s₀}

/-- **Moves for other orders of the crossings** differ by isomorphisms: a Reidemeister or Morse move
between diagrams with any orders of the crossings has the chain maps of the same move with its
crossings first, composed with the isomorphisms of the reorderings before and after it. -/
theorem OrderedMove.exists_iso_between {m : ℕ} {J : D.PieceRegion (withActive L T) → Fin m}
    {ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T)}
    {hJ : D.IsRegionGluing (withActive L T) J} {m' : ℕ}
    {J' : D.PieceRegion (withActive L' T) → Fin m'}
    {ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T)}
    {hJ' : D.IsRegionGluing (withActive L' T) J'}
    (ρ : Reordering X (D.composite (withActive L T) J ν hJ))
    (ρ' : Reordering (D.composite (withActive L' T) J' ν' hJ') Y) :
    ∃ (e : recordComplex R ω X ≅ recordComplex R ω (D.composite (withActive L T) J ν hJ))
      (e' : recordComplex R ω (D.composite (withActive L' T) J' ν' hJ') ≅ recordComplex R ω Y),
      IsActMap T (.reordering ρ : OrderedMove D T _ _) e.hom ∧
      IsActMap T (.reordering ρ' : OrderedMove D T _ _) e'.hom ∧
      ∀ (σ : LocalStep L L') (φ : recordComplex R ω X ⟶ recordComplex R ω Y),
        IsActMap T (OrderedMove.between ρ σ ρ') φ ↔
          ∃ ψ, IsActMap T (OrderedMove.interaction σ) ψ ∧ φ = e.hom ≫ ψ ≫ e'.hom := by
  obtain ⟨e, he⟩ := ρ.exists_iso (R := R) (ω := ω)
  obtain ⟨e', he'⟩ := ρ'.exists_iso (R := R) (ω := ω)
  refine ⟨e, e', (he D T _).2 rfl, (he' D T _).2 rfl, fun σ φ => ⟨?_, ?_⟩⟩
  · rintro ⟨τ, ψ, τ', hτ, hψ, hτ', rfl⟩
    obtain rfl := (he D T τ).1 hτ
    obtain rfl := (he' D T τ').1 hτ'
    exact ⟨ψ, hψ, rfl⟩
  · rintro ⟨ψ, hψ, rfl⟩
    exact ⟨_, ψ, _, (he D T _).2 rfl, hψ, (he' D T _).2 rfl, rfl⟩

end FurtherNotions.ClarkMorrisonWalker
