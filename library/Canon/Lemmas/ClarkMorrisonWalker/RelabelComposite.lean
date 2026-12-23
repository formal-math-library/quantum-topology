/-
Two reorderings glue to the reordering by the composite.
-/
import Canon.Lemmas.ClarkMorrisonWalker.RelabelChainMap
import Canon.Lemmas.ClarkMorrisonWalker.SaddleComposite

/-!
# Composites of reorderings

The surfaces of two relabellings glue to the surface of the composite relabelling, and the signs
multiply, so the chain maps compose to the chain map of the composite.

## Main result

* `ClarkMorrisonWalker.relabelSurface_comp_relabelSurface`.
-/

namespace ClarkMorrisonWalker

open Diagram Diagram.PD BarNatan Sum

namespace SmoothingIso

variable {S S' S'' : DisorientedSmoothing}

/-- One isomorphism of smoothings after the other. -/
def trans (σ : SmoothingIso S S') (σ' : SmoothingIso S' S'') : SmoothingIso S S'' where
  circle := σ.circle.trans σ'.circle
  source := σ.source.trans σ'.source
  sink := σ.sink.trans σ'.sink
  interval_source s b := by
    show S''.interval (σ'.source (σ.source s), b) = _
    rw [σ'.interval_source, σ.interval_source]
    rfl

/-- An isomorphism is given by its bijections of circles, sources and sinks. -/
theorem ext' {σ τ : SmoothingIso S S'} (hc : σ.circle = τ.circle) (hs : σ.source = τ.source)
    (ht : σ.sink = τ.sink) : σ = τ := by
  cases σ; cases τ; simp_all

end SmoothingIso

/-- Carrying twice is carrying along the composites. -/
theorem DisorientedSurface.carry_carry {S S' S'' T T' T'' : DisorientedSmoothing}
    (Y : DisorientedSurface S T) (σ : SmoothingIso S S') (τ : SmoothingIso T T')
    (σ' : SmoothingIso S' S'') (τ' : SmoothingIso T' T'') :
    ((Y.carry σ τ).carry σ' τ').IsHomeomorphic (Y.carry (σ.trans σ') (τ.trans τ')) := by
  refine ⟨Equiv.refl _, Equiv.refl _, fun m => ?_, fun p => ?_, fun _ => rfl, fun _ => rfl⟩
  · rcases m with (s | t) | (s | t) <;> rfl
  · rcases p with c | c | ⟨z, b⟩ <;> rfl

variable {X Y Z : OrientedTangleDiagram []} {e : Fin X.numCrossings ≃ Fin Y.numCrossings}
  {r : Fin X.numCrossings → Fin 4} {π : Fin X.arcs.loops ≃ Fin Y.arcs.loops}
  {f : Fin Y.numCrossings ≃ Fin Z.numCrossings} {r' : Fin Y.numCrossings → Fin 4}
  {π' : Fin Y.arcs.loops ≃ Fin Z.arcs.loops}
  (h : X.IsRelabelling Y e r π) (h' : Y.IsRelabelling Z f r' π')
  (h'' : X.IsRelabelling Z (e.trans f) (fun c => r c + r' (e c)) (π.trans π'))
  (a : Fin X.numCrossings → Bool)

/-- The renaming of the composite renames points as the two do one after the other. -/
theorem point_relabelRenaming_trans (p : X.toCode.1.Dart ⊕ Fin X.toCode.1.loops) :
    (relabelRenaming h'').point p = (relabelRenaming h').point ((relabelRenaming h).point p) := by
  rcases p with ⟨c, i⟩ | l
  · refine congrArg Sum.inl (Prod.ext rfl ?_)
    exact (add_assoc (i : ZMod 4) (id (r c)) (id (r' (e c)))).symm
  · rfl

/-- The isomorphism of smoothings of the composite is the composite of the two. -/
theorem smoothingIso_relabelRenaming_trans :
    (relabelRenaming h'').smoothingIso a =
      ((relabelRenaming h).smoothingIso a).trans
        ((relabelRenaming h').smoothingIso ((relabelRenaming h).state a)) := by
  refine SmoothingIso.ext' (Equiv.ext fun C => Subtype.ext ?_)
    (Equiv.ext fun c => Subtype.ext rfl) (Equiv.ext fun c => Subtype.ext rfl)
  show (relabelRenaming h'').circleMap a C.1 = (relabelRenaming h').circleMap
    ((relabelRenaming h).state a) ((relabelRenaming h).circleMap a C.1)
  rcases X.toCode.1.exists_eq_dartCircle_or_eq_loopCircle a C.1 with ⟨d, hd⟩ | ⟨l, hl⟩
  · refine (congrArg _ hd).trans (((relabelRenaming h'').circleMap_dartCircle a d).trans ?_)
    have key := ((congrArg (Z.toCode.1.dartCircle
        ((relabelRenaming h').state ((relabelRenaming h).state a)))
      (Sum.inl.inj (point_relabelRenaming_trans h h' h'' (.inl d)))).trans
      ((relabelRenaming h').circleMap_dartCircle ((relabelRenaming h).state a)
        ((relabelRenaming h).dart d)).symm).trans
      (congrArg ((relabelRenaming h').circleMap ((relabelRenaming h).state a))
        ((((relabelRenaming h).circleMap_dartCircle a d).symm).trans
          (congrArg ((relabelRenaming h).circleMap a) hd.symm)))
    exact key
  · refine (congrArg _ hl).trans ?_
    exact Eq.symm ((congrArg (fun D => (relabelRenaming h').circleMap _ ((relabelRenaming h).circleMap a D)) hl).trans rfl)

/-- **The surfaces of two relabellings glue to that of their composite.** -/
theorem relabelSurface_comp_relabelSurface
    (hp : IsSeamPairing (stateMate (relabelMate e (a := a) (a' := (relabelRenaming h).state a))))
    (hq : IsSeamPairing (stateMate (relabelMate f (a := (relabelRenaming h).state a)
      (a' := (relabelRenaming h').state ((relabelRenaming h).state a)))))
    (hr : IsSeamPairing (stateMate (relabelMate (X := X) (Y := Z) (e.trans f) (a := a)
      (a' := (relabelRenaming h'').state a)))) :
    ((stateSurface hp (RelabelJoin e r π)).comp
        (stateSurface hq (RelabelJoin f r' π'))).IsHomeomorphic
      (stateSurface hr (RelabelJoin (e.trans f) (fun c => r c + r' (e c)) (π.trans π'))) := by
  let P := X.toCode.1.saddleSurface X.toCode.2 a a
  let α := (relabelRenaming h).smoothingIso a
  let β := (relabelRenaming h').smoothingIso ((relabelRenaming h).state a)
  have h₂ : (stateSurface hq (RelabelJoin f r' π')).IsHomeomorphic (P.carry α (α.trans β)) :=
    (relabelSurface_carry h' _ hq).trans
      ((((relabelRenaming h).saddle_carry a a).carry (SmoothingIso.refl _) β).trans
        (DisorientedSurface.carry_carry P α α (SmoothingIso.refl _) β))
  have hPP : (P.comp P).IsHomeomorphic P :=
    saddleSurface_comp_isHomeomorphic fun c => .inl Iff.rfl
  refine (((relabelSurface_carry h a hp).comp h₂).trans
    ((DisorientedSurface.carry_comp_carry P P (SmoothingIso.refl _) α (α.trans β)).trans
      (hPP.carry _ _))).trans ?_
  refine (?_ : (P.carry (SmoothingIso.refl _) (α.trans β)).IsHomeomorphic _).trans
    (relabelSurface_carry h'' a hr).symm
  rw [smoothingIso_relabelRenaming_trans h h' h'' a]
  exact DisorientedSurface.IsHomeomorphic.rfl' _

include h h' in
/-- Two relabellings one after the other are a relabelling, by the composite bijections and the
sums of the turns. -/
theorem isRelabelling_trans :
    X.IsRelabelling Z (e.trans f) (fun c => r c + r' (e c)) (π.trans π') := by
  obtain ⟨hp, ho, hs, eR, hr, hb, hsd, hl⟩ := h
  obtain ⟨hp', ho', hs', eR', hr', hb', hsd', hl'⟩ := h'
  have hx : ∀ x : ArcEnd (Fin X.numCrossings) (fun _ => 4) 0,
      TangleDiagram.relabel (e.trans f) (fun c => r c + r' (e c)) x =
        TangleDiagram.relabel f r' (TangleDiagram.relabel e r x) := by
    rintro (q | ⟨c, p⟩)
    · rfl
    · exact congrArg (fun i => (Sum.inr ⟨f (e c), i⟩ : ArcEnd (Fin Z.numCrossings) (fun _ => 4) 0))
        (add_assoc p (r c) (r' (e c))).symm
  refine ⟨fun x => ?_, fun c => ?_, fun x => ?_, eR.trans eR', fun x => ?_, ?_, fun l => ?_,
    fun l => ?_⟩
  · exact (congrArg Z.arcs.pair (hx x)).trans
      ((hp' _).trans ((congrArg _ (hp x)).trans (hx _).symm))
  · show Z.oddOver (f (e c)) = _
    rw [ho', ho]
    have key : ∀ (v : Bool) (i j : Fin 4), ((v != decide (i = 1 ∨ i = 3)) != decide (j = 1 ∨ j = 3)) =
        (v != decide (i + j = 1 ∨ i + j = 3)) := by decide
    exact key _ _ _
  · exact (congrArg Z.start (hx x)).trans ((hs' _).trans (hs x))
  · exact (congrArg Z.region (hx x)).trans ((hr' _).trans (congrArg eR' (hr x)))
  · exact hb'.trans (congrArg eR' hb)
  · exact (hsd' _).trans ((congrArg _ (hsd l)).trans (Sym2.map_map ..))
  · exact (hl' _).trans (congrArg eR' (hl l))

section entries

open CategoryTheory

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- Between corresponding states the entry of a relabelling is the signed surface. -/
theorem eq_of_isRelabelEntry_state {x : stateObject R ω X a ⟶
      stateObject R ω Y ((relabelRenaming h).state a)}
    (hx : IsRelabelEntry e r π a ((relabelRenaming h).state a) x) :
    x = relabelEntry R ω h a ((relabelRenaming h).state a) := by
  rw [relabelEntry_self]
  obtain ⟨-, ⟨-, hs, rfl⟩ | ⟨hne, -⟩⟩ := hx
  · rfl
  · exact absurd ((relabelRenaming h).state_crossing a) hne

include h h' h'' in
/-- **Entries of two relabellings compose to an entry of the composite.** -/
theorem relabelEntry_comp_relabelEntry (hsign : relabelSign (X := X) (Y := Z) (e.trans f) a =
      relabelSign e a * relabelSign f ((relabelRenaming h).state a)) :
    relabelEntry R ω h a ((relabelRenaming h).state a) ≫
        relabelEntry R ω h' ((relabelRenaming h).state a)
          ((relabelRenaming h').state ((relabelRenaming h).state a)) =
      relabelEntry R ω h'' a ((relabelRenaming h'').state a) := by
  refine ((congrArg₂ (· ≫ ·) (relabelEntry_self h a) (relabelEntry_self h' _)).trans ?_).trans
    (relabelEntry_self h'' a).symm
  rw [Linear.smul_comp, Linear.comp_smul, smul_smul, hsign, Int.cast_mul]
  refine congrArg _ ((DisCob.ofCobordism_comp _ _).trans (congrArg DisCob.ofCobordism ?_))
  exact Quotient.sound (relabelSurface_comp_relabelSurface h h' h'' a _ _ _)

include h h' h'' in
/-- **Chain maps of two relabellings compose to a chain map of the composite.** -/
theorem isRelabelEntry_comp
    {φ : recordComplex R ω X ⟶ recordComplex R ω Y} {ψ : recordComplex R ω Y ⟶ recordComplex R ω Z}
    (hφ : ∀ s t, IsRelabelEntry e r π s t (chainEntry φ s t))
    (hψ : ∀ s t, IsRelabelEntry f r' π' s t (chainEntry ψ s t))
    (hsign : ∀ s, relabelSign (X := X) (Y := Z) (e.trans f) s =
      relabelSign e s * relabelSign f ((relabelRenaming h).state s))
    (a : Fin X.numCrossings → Bool) (u : Fin Z.numCrossings → Bool) :
    IsRelabelEntry (X := X) (Y := Z) (e.trans f) (fun c => r c + r' (e c)) (π.trans π') a u
      (chainEntry (φ ≫ ψ) a u) := by
  have hzero : ∀ t, t ≠ (relabelRenaming h).state a → chainEntry φ a t = 0 := fun t ht => by
    rcases (hφ a t).2 with ⟨hc, -⟩ | ⟨-, e0⟩
    · refine absurd (funext fun y => ?_) ht
      obtain ⟨c, rfl⟩ := e.surjective y
      exact (hc c).trans ((relabelRenaming h).state_crossing a c).symm
    · exact e0
  by_cases hu : Z.toCode.1.stateHeight Z.toCode.2 u = X.toCode.1.stateHeight X.toCode.2 a
  · let t₀ : Y.toCode.1.StateLayer Y.toCode.2 (X.toCode.1.stateHeight X.toCode.2 a) :=
      ⟨(relabelRenaming h).state a, stateHeight_relabel h a⟩
    have hf : ∀ t : Y.toCode.1.StateLayer Y.toCode.2 (X.toCode.1.stateHeight X.toCode.2 a),
        φ.f _ ⟨a, rfl⟩ t = chainEntry φ a t.1 := fun t =>
        (dif_pos (α := stateObject R ω X a ⟶ stateObject R ω Y t.1)
          (t := fun hr => φ.f _ ⟨a, rfl⟩ ⟨t.1, hr⟩) t.2).symm
    have hg : ψ.f (X.toCode.1.stateHeight X.toCode.2 a) t₀ ⟨u, hu⟩ =
        chainEntry ψ ((relabelRenaming h).state a) u := by
      have key : ∀ (i : ℤ) (h₁ : Y.toCode.1.stateHeight Y.toCode.2 ((relabelRenaming h).state a) = i)
          (h₂ : Z.toCode.1.stateHeight Z.toCode.2 u = i),
          ψ.f i ⟨_, h₁⟩ ⟨u, h₂⟩ = chainEntry ψ ((relabelRenaming h).state a) u := by
        rintro i rfl h₂
        exact (dif_pos (α := stateObject R ω Y ((relabelRenaming h).state a) ⟶ stateObject R ω Z u)
          (t := fun hr => ψ.f _ ⟨_, rfl⟩ ⟨u, hr⟩) h₂).symm
      exact key _ t₀.2 hu
    have hsum : chainEntry (φ ≫ ψ) a u =
        chainEntry φ a ((relabelRenaming h).state a) ≫
          chainEntry ψ ((relabelRenaming h).state a) u := by
      refine (dif_pos hu).trans ((Mat_.comp_apply _ _ _ _).trans
        ((Fintype.sum_eq_single t₀ fun t ht => ?_).trans (congrArg₂ (· ≫ ·) (hf t₀) hg)))
      exact (congrArg (· ≫ _) ((hf t).trans (hzero _ fun e => ht (Subtype.ext e)))).trans
        Limits.zero_comp
    rw [hsum]
    refine ⟨h'', ?_⟩
    by_cases ha : ∀ c, u ((e.trans f) c) = a c
    · obtain rfl : u = (relabelRenaming h').state ((relabelRenaming h).state a) := funext fun z => by
        obtain ⟨c, rfl⟩ := (e.trans f).surjective z
        exact (ha c).trans (((relabelRenaming h).state_crossing a c).symm.trans
          ((relabelRenaming h').state_crossing _ (e c)).symm)
      have key := (congrArg₂ (· ≫ ·) (eq_of_isRelabelEntry_state h a (hφ _ _))
        (eq_of_isRelabelEntry_state h' _ (hψ ((relabelRenaming h).state a)
          ((relabelRenaming h').state ((relabelRenaming h).state a))))).trans
        (relabelEntry_comp_relabelEntry (R := R) (ω := ω) h h' h'' a (hsign a))
      have hc := (isRelabelEntry_relabelEntry (R := R) (ω := ω) h'' a
        ((relabelRenaming h'').state a)).2
      rw [← key] at hc
      exact hc
    · refine .inr ⟨ha, ?_⟩
      rcases (hψ ((relabelRenaming h).state a) u).2 with ⟨hc, -⟩ | ⟨-, e0⟩
      · exact absurd (fun c => (hc (e c)).trans ((relabelRenaming h).state_crossing a c)) ha
      · rw [e0, Limits.comp_zero]
  · rw [show chainEntry (φ ≫ ψ) a u = 0 from dif_neg hu]
    refine ⟨h'', .inr ⟨fun ha => hu ?_, rfl⟩⟩
    obtain rfl : u = (relabelRenaming h'').state a := funext fun z => by
      obtain ⟨c, rfl⟩ := (e.trans f).surjective z
      exact (ha c).trans ((relabelRenaming h'').state_crossing a c).symm
    exact stateHeight_relabel h'' a

end entries

end ClarkMorrisonWalker
