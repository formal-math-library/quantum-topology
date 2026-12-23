import Canon.AlgebraicTopology.Spectrum.Equivariant.Transfer.TransferMaps.Restriction

/-!
# Restriction of stable classes to a subgroup

A criterion for the restriction of stable classes from a group to a subgroup to be bijective: it is
enough to have a transfer of representatives in the opposite direction that is inverse to the
restriction up to homotopy and stabilisation.

## Main results

* `ComplementaryLemmas.TransferMaps.cls_eq_cls_iff`: representatives have the same class when they are
  homotopic after stabilisation.
* `ComplementaryLemmas.TransferMaps.bijective_restrictClass`: the criterion.
* `ComplementaryLemmas.TransferMaps.joinRep`: the representative given by a map in two sphere variables.
* `ComplementaryLemmas.TransferMaps.homot_of_isJoinable`: homotopies given by such maps.
-/

open CategoryTheory OnePoint Topology unitInterval

universe w u v v'

noncomputable section

namespace ComplementaryLemmas.TransferMaps

open CoordinateFree CoordinateFree.GPrespectrum

section Homotopy

variable {G : Type w} [Group G] [TopologicalSpace G] {U : Type u} [NormedAddCommGroup U]
  [InnerProductSpace ℝ U] {𝒰 : GUniverse G U} {A : Type v'} [TopologicalSpace A]
  {X : GPrespectrum.{w, u, v} 𝒰} {H : Subgroup G} {T : 𝒰.indexingSet} {B : Set A}
  {a : G → A → A}

theorem homot_iff {W : 𝒰.indexingSet} {f f' : X.StableRep H T B a W} : f.Homot f' ↔
    ContinuousMap.HomotopicWith f.toFun f'.toFun fun k => (∀ y, k (∞, y) = X.base W) ∧
      (∀ p, ∀ y ∈ B, k (p, y) = X.base W) ∧ ∀ g ∈ H, ∀ (p q : ↥(W.1 ⊓ T.1ᗮ)) y,
        (q : U) = 𝒰.act g p → k (.some q, a g y) = X.act W g (k (.some p, y)) := by
  refine ⟨fun ⟨F, h0, h1, hi, hb, ha⟩ => ⟨⟨⟨F, h0, fun ⟨p, y⟩ => ?_⟩,
    fun t => ⟨hi t, hb t, ha t⟩⟩⟩, fun ⟨F⟩ => ⟨F.toContinuousMap, F.map_zero_left,
      fun _ _ => F.map_one_left _, fun t => (F.prop' t).1, fun t => (F.prop' t).2.1,
      fun t => (F.prop' t).2.2⟩⟩
  induction p using OnePoint.rec with
  | infty => exact (hi 1 y).trans (f'.map_infty y).symm
  | coe p => exact h1 p y

theorem homot_symm {W : 𝒰.indexingSet} {f f' : X.StableRep H T B a W} (h : f.Homot f') :
    f'.Homot f :=
  homot_iff.2 (homot_iff.1 h).symm

theorem homot_trans {W : 𝒰.indexingSet} {f f' f'' : X.StableRep H T B a W} (h : f.Homot f')
    (h' : f'.Homot f'') : f.Homot f'' :=
  homot_iff.2 ((homot_iff.1 h).trans (homot_iff.1 h'))

/-- Two representatives have the same stable class if and only if their stabilisations to some
common indexing space are homotopic. -/
theorem cls_eq_cls_iff {V V' : 𝒰.indexingSet} {f : X.StableRep H T B a V}
    {f' : X.StableRep H T B a V'} : f.cls = f'.cls ↔
      ∃ (W : 𝒰.indexingSet) (h : V.1 ≤ W.1) (h' : V'.1 ≤ W.1), (f.stab h).Homot (f'.stab h') := by
  refine ⟨fun e => ?_, fun ⟨W, h, h', hh⟩ => (f.cls_stab h).symm.trans
    (hh.cls_eq.trans (f'.cls_stab h'))⟩
  suffices key : ∀ x y : Σ W, X.StableRep H T B a W, Relation.EqvGen
      (fun f f' : Σ W, X.StableRep H T B a W => f.2.Stabilizes f'.2) x y →
        ∃ (W : 𝒰.indexingSet) (h : x.1.1 ≤ W.1) (h' : y.1.1 ≤ W.1),
          (x.2.stab h).Homot (y.2.stab h') from key ⟨V, f⟩ ⟨V', f'⟩ (Quot.eqvGen_exact e)
  intro x y hxy
  induction hxy with
  | rel x y hs =>
    obtain ⟨h, hh⟩ := hs.homot
    exact ⟨y.1, h, le_rfl, y.2.stab_self.symm ▸ homot_symm hh⟩
  | refl x => exact ⟨x.1, le_rfl, le_rfl, StableRep.Homot.refl _⟩
  | symm x y _ ih => exact let ⟨W, h, h', hh⟩ := ih; ⟨W, h', h, homot_symm hh⟩
  | trans x y z _ _ ih ih' =>
    obtain ⟨W, h₁, h₂, hh⟩ := ih
    obtain ⟨W', h₁', h₂', hh'⟩ := ih'
    have hl : W.1 ≤ (indexSup W W').1 := le_sup_left
    have hr : W'.1 ≤ (indexSup W W').1 := le_sup_right
    have e := StableRep.stab_homot hl hh
    have e' := StableRep.stab_homot hr hh'
    rw [StableRep.stab_stab, StableRep.stab_stab] at e e'
    exact ⟨_, _, _, homot_trans e e'⟩

end Homotopy

section Restriction

variable {G : Type} [Group G] [TopologicalSpace G] {U : Type} [NormedAddCommGroup U]
  [InnerProductSpace ℝ U] {𝒰 : GUniverse G U} {H : Subgroup G} {X : GPrespectrum.{0, 0, 0} 𝒰}
  {Y : GPrespectrum.{0, 0, 0} (restrictUniverse H 𝒰)} {T : 𝒰.indexingSet} {A : Type}
  [TopologicalSpace A] {B : Set A} {a : G → A → A}
  {e : ∀ W : 𝒰.indexingSet, C(X.space W, Y.space (restrictIndex H W))} (he : IsRestrictionMap e)

theorem restrictRep_stab {V W : 𝒰.indexingSet} (h : V.1 ≤ W.1) (f : X.StableRep ⊤ T B a V) :
    restrictRep he (f.stab h) = (restrictRep he f).stab (W := restrictIndex H W) h := by
  refine StableRep.ext (ContinuousMap.ext fun ⟨p, y⟩ => ?_)
  induction p using OnePoint.rec with
  | infty => exact he.1 W
  | coe p => exact he.2.2 V W h _ _

/-- The restriction of stable classes from `G` to `H` is bijective if there is a transfer of
representatives in the opposite direction that respects homotopies and is inverse to the restriction
up to homotopy and stabilisation. -/
theorem bijective_restrictClass (hE : ∀ W : 𝒰.indexingSet, T.1 ≤ W.1 →
    ∃ (V : 𝒰.indexingSet) (h : W.1 ≤ V.1) (E : Y.StableRep ⊤ (restrictIndex H T) B (fun h => a h)
      (restrictIndex H W) → X.StableRep ⊤ T B a V), (∀ g g', g.Homot g' → (E g).Homot (E g')) ∧
        (∀ g, (restrictRep he (E g)).Homot (g.stab (W := restrictIndex H V) h)) ∧
          ∀ f, (E (restrictRep he f)).Homot (f.stab h)) :
    Function.Bijective (restrictClass (T := T) (B := B) (a := a) he) := by
  have hW : ∀ W : (restrictUniverse H 𝒰).indexingSet, ∃ W' : 𝒰.indexingSet, W.1 ≤ W'.1 :=
    fun W => let ⟨V, h₁, h₂, h₃⟩ := 𝒰.exists_invariant_le W.1 W.2.1; ⟨⟨V, h₁, h₂⟩, h₃⟩
  constructor
  · intro x y hxy
    induction x using Quot.ind with | mk f => ?_
    induction y using Quot.ind with | mk f' => ?_
    obtain ⟨V₁, f⟩ := f
    obtain ⟨V₂, f'⟩ := f'
    obtain ⟨W, h, h', hh⟩ := cls_eq_cls_iff.1
      (show (restrictRep he f).cls = (restrictRep he f').cls from hxy)
    obtain ⟨W', hW'⟩ := hW W
    have hW'' : W.1 ≤ (restrictIndex H W').1 := hW'
    have hh := StableRep.stab_homot hW'' hh
    have h₁ : V₁.1 ≤ W'.1 := h.trans hW'
    have h₂ : V₂.1 ≤ W'.1 := h'.trans hW'
    rw [StableRep.stab_stab, StableRep.stab_stab] at hh
    obtain ⟨V, hV, E, hE, -, hE'⟩ := hE W' (f.le.trans h₁)
    have key := homot_trans (homot_symm (hE' (f.stab h₁))) (homot_trans (hE _ _
      ((restrictRep_stab he h₁ f).symm ▸ (restrictRep_stab he h₂ f').symm ▸ hh)) (hE' (f'.stab h₂)))
    exact ((f.cls_stab h₁).symm.trans ((f.stab h₁).cls_stab hV).symm).trans
      (key.cls_eq.trans (((f'.stab h₂).cls_stab hV).trans (f'.cls_stab h₂)))
  · intro y
    induction y using Quot.ind with | mk g => ?_
    obtain ⟨W, g⟩ := g
    obtain ⟨W', hW'⟩ := hW W
    obtain ⟨V, hV, E, -, hE, -⟩ := hE W' (g.le.trans hW')
    let g' := g.stab (W := restrictIndex H W') hW'
    exact ⟨(E g').cls, (hE g').cls_eq.trans ((g'.cls_stab _).trans (g.cls_stab _))⟩

end Restriction

section Join

variable {G : Type w} [Group G] [TopologicalSpace G] {U : Type u} [NormedAddCommGroup U]
  [InnerProductSpace ℝ U] {𝒰 : GUniverse G U} {A : Type v'} [TopologicalSpace A]
  {X : GPrespectrum.{w, u, v} 𝒰} {T W V : 𝒰.indexingSet} {B : Set A}

/-- An equivariant map on `S^{W-T} × A × S^{V-W}` that is trivial at infinity in both spheres and on
the points over `B`. -/
structure IsJoinable (B : Set A)
    (K : C(OnePoint ↥(W.1 ⊓ T.1ᗮ) × A × OnePoint ↥(V.1 ⊓ W.1ᗮ), X.space V)) : Prop where
  left : ∀ y r, K (∞, y, r) = X.base V
  right : ∀ q y, K (q, y, ∞) = X.base V
  base : ∀ q, ∀ y ∈ B, ∀ r, K (q, y, r) = X.base V
  act : ∀ g (q q' : ↥(W.1 ⊓ T.1ᗮ)) y (r r' : ↥(V.1 ⊓ W.1ᗮ)), (q' : U) = 𝒰.act g q →
    (r' : U) = 𝒰.act g r → K (.some q', y, .some r') = X.act V g (K (.some q, y, .some r))

/-- The representative on `S^{V-T} ∧ A/B` that is given at `q + r` by a map of `q` in `W - T` and
`r` in `V - W`. -/
def joinRep (hT : T.1 ≤ W.1) (h : W.1 ≤ V.1)
    (K : C(OnePoint ↥(W.1 ⊓ T.1ᗮ) × A × OnePoint ↥(V.1 ⊓ W.1ᗮ), X.space V))
    (hK : IsJoinable B K) : X.StableRep ⊤ T B (fun _ y => y) V where
  le := hT.trans h
  toFun := onePointSplitExt (stabSplit hT h) (Function.LeftInverse.isClosedEmbedding
    (stabJoin_split hT h) (stabJoin hT h).continuous (stabSplit hT h).continuous) (X.base V) K
      hK.left hK.right
  map_infty _ := rfl
  map_base p y hy := by
    induction p using OnePoint.rec with
    | infty => rfl
    | coe p => exact hK.base _ y hy _
  map_act g _ p q y hq :=
    let ⟨h₁, h₂⟩ := stabSplit_act hT h g p q hq
    hK.act g _ _ y _ _ h₁ h₂

/-- Representatives are homotopic if they are the ends of a map in two sphere variables with a
parameter in the interval. -/
theorem homot_of_isJoinable (hT : T.1 ≤ W.1) (h : W.1 ≤ V.1)
    {f f' : X.StableRep ⊤ T B (fun _ y => y) V}
    {L : C(OnePoint ↥(W.1 ⊓ T.1ᗮ) × (I × A) × OnePoint ↥(V.1 ⊓ W.1ᗮ), X.space V)}
    (hL : IsJoinable (Prod.snd ⁻¹' B) L)
    (h₀ : ∀ p y, L (.some (stabSplit hT h p).1, (0, y), .some (stabSplit hT h p).2) =
      f.toFun (.some p, y))
    (h₁ : ∀ p y, L (.some (stabSplit hT h p).1, (1, y), .some (stabSplit hT h p).2) =
      f'.toFun (.some p, y)) : f.Homot f' := by
  refine ⟨(joinRep hT h L hL).toFun.comp ⟨fun x => (x.2.1, x.1, x.2.2), by fun_prop⟩, ?_, h₁,
    fun _ _ => rfl, fun t p y hy => (joinRep hT h L hL).map_base p (t, y) hy,
    fun t g _ p q y hq => (joinRep hT h L hL).map_act g (Subgroup.mem_top g) p q (t, y) hq⟩
  rintro ⟨p, y⟩
  induction p using OnePoint.rec with
  | infty => exact (f.map_infty y).symm
  | coe p => exact h₀ p y

/-- A homotopy of representatives is a representative with a parameter in the interval. -/
theorem exists_rep_of_homot {H : Subgroup G} {f f' : X.StableRep H T B (fun _ y => y) W}
    (h : f.Homot f') : ∃ F : X.StableRep H T (Prod.snd ⁻¹' B) (fun _ (y : I × A) => y) W,
      (∀ q y, F.toFun (q, 0, y) = f.toFun (q, y)) ∧
        ∀ q y, F.toFun (q, 1, y) = f'.toFun (q, y) := by
  obtain ⟨F⟩ := homot_iff.1 h
  exact ⟨⟨f.le, F.toContinuousMap.comp ⟨fun x => (x.2.1, x.1, x.2.2), by fun_prop⟩,
    fun y => (F.prop' y.1).1 y.2, fun p y hy => (F.prop' y.1).2.1 p y.2 hy,
    fun g hg p q y hq => (F.prop' y.1).2.2 g hg p q y.2 hq⟩, fun q y => F.map_zero_left (q, y),
    fun q y => F.map_one_left (q, y)⟩

end Join

end ComplementaryLemmas.TransferMaps
