import Canon.AlgebraicTopology.Spectrum.Orthogonal.SemifreeAction

noncomputable section

namespace SemifreeActionSanity

open OrthogonalEmbeddingSpace CategoryTheory
open scoped OnePoint

/-- The point `(−Id_ℝ, 0) = (Id_ℝ, 0) · (−1)` of `O(ℝ, ℝ)`.
See more: Schwede, Global homotopy theory, Construction 3.1.1 (pdf p. 246).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
def negPt : OrthogonalEmbeddingSpace ℝ ℝ :=
  precomp (LinearIsometryEquiv.neg ℝ) (OrthogonalEmbeddingSpace.id ℝ)

/-- `(−Id, 0) ≠ (Id, 0)` in `O(ℝ, ℝ)`.
See more: Schwede, Global homotopy theory, Construction 3.1.1 (pdf p. 246).
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem negPt_ne_id : negPt ≠ OrthogonalEmbeddingSpace.id ℝ := fun h => by
  have h1 := congrArg (fun q : OrthogonalComplementBundle ℝ ℝ => q.1.1 1) (OnePoint.coe_injective h)
  change -(1 : ℝ) = 1 at h1
  norm_num at h1

/-- Over the trivial group the quotient map `O(ℝ, ℝ) → O(ℝ, ℝ)/e` is injective.
See more: Schwede, Global homotopy theory, Construction 4.1.23 (pdf p. 379).
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem mk_injective_trivial {x y : OrthogonalEmbeddingSpace ℝ ℝ}
    (h : (Quot.mk _ x : SemifreeLevel ℝ (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ))) = Quot.mk _ y) : x = y := by
  have hone : ∀ z : OrthogonalEmbeddingSpace ℝ ℝ, precomp 1 z = z := fun z => by
    induction z using OnePoint.rec with
    | infty => rfl
    | coe p => exact congrArg OnePoint.some (Subtype.ext (Prod.ext
        (ContinuousLinearMap.ext fun _ => rfl) rfl))
  exact congrArg (Quot.lift (r := orbitRel ℝ (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ))) _root_.id
    (fun z _ ⟨g, hg⟩ => hg ▸ (hone z).symm)) h

/-- The class of a point of `O(V, W)` is the base point of `O(V, W)/G` exactly when the
point is `∞` (the action `x ↦ x · g` fixes `∞` and moves no other point to it).
See more: Schwede, Global homotopy theory, Construction 4.1.23 (pdf p. 379).
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem mk_eq_base_iff {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] {G : Type} [Group G]
    {ρ : G →* (V ≃ₗᵢ[ℝ] V)} (x : OrthogonalEmbeddingSpace V W) :
    (Quot.mk _ x : SemifreeLevel W ρ) = SemifreeLevel.base W ρ ↔ x = ∞ := by
  have key : ∀ a b : OrthogonalEmbeddingSpace V W, orbitRel W ρ a b → (a = ∞) = (b = ∞) := by
    rintro a b ⟨g, rfl⟩
    induction a using OnePoint.rec with
    | infty => rfl
    | coe p => exact propext ⟨fun h => absurd h (OnePoint.coe_ne_infty _),
        fun h => absurd h (OnePoint.coe_ne_infty _)⟩
  constructor
  · intro h
    exact (congrArg (Quot.lift (fun y => y = ∞) key) h).mpr rfl
  · rintro rfl
    rfl

/-- `SemifreeLevel.act`, computed: in `O(ℝ, ℝ)/e`, `(−Id, 0) ∘ [Id] = [(−Id, 0)]`, which is not
`[Id]` and not the base point. A reading in which `f` acts trivially, or collapses every level to
its base point, fails it.
See more: Schwede, Global homotopy theory, Construction 4.1.23 (pdf pp. 378-379).
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem act_negPt_trivial :
    let x : SemifreeLevel ℝ (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ)) := Quot.mk _ (OrthogonalEmbeddingSpace.id ℝ)
    x.act negPt = Quot.mk _ negPt ∧ x.act negPt ≠ x ∧
      x.act negPt ≠ SemifreeLevel.base ℝ (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ)) := by
  intro x
  have h : x.act negPt = Quot.mk _ negPt := congrArg (Quot.mk _) (id_comp' negPt)
  refine ⟨h, fun h' => negPt_ne_id (mk_injective_trivial (h.symm.trans h')), fun h' => ?_⟩
  rw [h, mk_eq_base_iff] at h'
  exact OnePoint.coe_ne_infty _ h'

/-- `SemifreeLevel.act`, computed: in `O(ℝ, ℝ)/O(1)` the same action lands on `[Id]`: the action
of `O` is on classes, and `(−Id, 0) = Id · (−1)` is in the orbit of `Id`.
See more: Schwede, Global homotopy theory, Construction 4.1.23 (pdf pp. 378-379).
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem act_negPt_orthogonal :
    (SemifreeLevel.unit (MonoidHom.id (ℝ ≃ₗᵢ[ℝ] ℝ))).act negPt =
      SemifreeLevel.unit (MonoidHom.id (ℝ ≃ₗᵢ[ℝ] ℝ)) :=
  (congrArg (Quot.mk _) (id_comp' negPt)).trans
    (Quot.sound ⟨LinearIsometryEquiv.neg ℝ, rfl⟩).symm

/-- `SemifreeLevel.unit`, computed: the generator `[Id_V]` is never the base point, for every
`V` (also `V = 0`) and every `G`: the non-base point of `S⁰` survives in level `V`.
See more: Schwede, Global homotopy theory, Construction 4.1.23 (pdf p. 379).
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem unit_ne_base {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {G : Type}
    [Group G] (ρ : G →* (V ≃ₗᵢ[ℝ] V)) :
    SemifreeLevel.unit ρ ≠ SemifreeLevel.base V ρ := fun h =>
  OnePoint.coe_ne_infty _ ((mk_eq_base_iff _).1 h)

/-- `SemifreeLevel.unit`, computed: in `O(ℝ, ℝ)/e` the generator `[Id]` is not the class of
`(−Id, 0)`, in `O(ℝ, ℝ)/O(1)` it is.
See more: Schwede, Global homotopy theory, Construction 4.1.23 (pdf p. 379).
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem unit_depends_on_G :
    SemifreeLevel.unit (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ)) ≠ Quot.mk _ negPt ∧
      SemifreeLevel.unit (MonoidHom.id (ℝ ≃ₗᵢ[ℝ] ℝ)) = Quot.mk _ negPt :=
  ⟨fun h => negPt_ne_id (mk_injective_trivial h).symm, Quot.sound ⟨LinearIsometryEquiv.neg ℝ, rfl⟩⟩

section Lift

variable (X : CoordinateFreeOrthogonalSpectrum.{0}) {V W : LinearIsometryEquivCat.{0}}
  {G : Type} [Group G] {ρ : G →* (V.carrier ≃ₗᵢ[ℝ] V.carrier)} (a : X.X V)
  (ha : ∀ g, X.act V V a
    (LinearIsometryEquivCat.toOrthogonalEmbeddingCat.map (show V ⟶ V from ρ g)) = a)

/-- `SemifreeLevel.lift`: it sends the base point to the base point and the generator to `a`; so
for `a` not the base point it is not constant (a reading of `f♭` as the constant map at `a`, or at
the base point, fails it).
See more: Schwede, Global homotopy theory, Construction 4.1.23 (pdf p. 379).
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem lift_base_unit (hne : a ≠ X.base V) :
    SemifreeLevel.lift X (W := W) a ha (SemifreeLevel.base W.carrier ρ) = X.base W ∧
      SemifreeLevel.lift X (W := V) a ha (SemifreeLevel.unit ρ) ≠
        SemifreeLevel.lift X (W := V) a ha (SemifreeLevel.base V.carrier ρ) := by
  refine ⟨X.act_infty V W a, fun h => hne ?_⟩
  rw [SemifreeLevel.lift_unit] at h
  exact h.trans (X.act_infty V V a)

/-- Uniqueness of the lift: if levelwise maps `hV` and `hW` send the unit to `a` and are
compatible with the action of `O(V, W)`, then `hW` equals `SemifreeLevel.lift X a ha`.
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem lift_unique (hV : SemifreeLevel V.carrier ρ → X.X V)
    (hW : SemifreeLevel W.carrier ρ → X.X W) (h₁ : hV (SemifreeLevel.unit ρ) = a)
    (h₂ : ∀ y (f : OrthogonalEmbeddingSpace V.carrier W.carrier),
      hW (y.act f) = X.act V W (hV y) f) :
    hW = SemifreeLevel.lift X a ha := by
  funext x
  obtain ⟨y⟩ := x
  have h := h₂ (SemifreeLevel.unit ρ) y
  rw [SemifreeLevel.unit_act, h₁] at h
  exact h

/-- Uniqueness of the induced morphism: a morphism of spectra `φ` out of
`semifreeLevelSpectrum ρ` that sends the unit at level `V` to `a` equals
`SemifreeLevel.liftHom X a ha`, and `liftHom` itself sends the unit to `a`.
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem liftHom_unique (φ : CoordinateFreeOrthogonalSpectrum.Hom (semifreeLevelSpectrum ρ) X)
    (h : φ.f V (SemifreeLevel.unit ρ) = a) :
    φ = SemifreeLevel.liftHom X a ha ∧ (SemifreeLevel.liftHom X a ha).f V
      (SemifreeLevel.unit ρ) = a := by
  refine ⟨?_, SemifreeLevel.lift_unit X a ha⟩
  have hf : φ.f = (SemifreeLevel.liftHom X a ha).f := funext fun W => funext fun x => by
    obtain ⟨y⟩ := x
    have h2 := φ.f_act V W (SemifreeLevel.unit ρ) y
    change φ.f W ((SemifreeLevel.unit ρ).act y) = _ at h2
    rw [SemifreeLevel.unit_act, h] at h2
    exact h2
  obtain ⟨f, _, _, _⟩ := φ
  subst hf
  rfl

end Lift

/-- `semifreeLevelSpectrum`, computed: for `V = ℝ` its level at the zero space has at most one
point (in the source's notation, the spectrum is `F_{G,V}A`).
See more: Schwede, Global homotopy theory, Construction 4.1.23 (pdf p. 379).
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem semifreeLevelSpectrum_level_zero {G : Type} [Group G] (ρ : G →* (ℝ ≃ₗᵢ[ℝ] ℝ)) :
    Subsingleton ((semifreeLevelSpectrum (V := ⟨ℝ⟩) ρ).X ⟨PUnit⟩) := by
  have hx : ∀ x : OrthogonalEmbeddingSpace ℝ PUnit, x = ∞ := fun x => by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe p =>
      have h := p.2.1 1
      simp at h
  refine ⟨fun a b => ?_⟩
  obtain ⟨x⟩ := a
  obtain ⟨y⟩ := b
  exact congrArg (Quot.mk _) ((hx x).trans (hx y).symm)

/-- `semifreeLevelSpectrum`, computed: over the trivial group, in level `ℝ` of `F_{e,ℝ}`, the
action of `(−Id, 0) ∈ O(ℝ, ℝ)` moves the generator `[Id]` to `[(−Id, 0)]`, not to itself and not
to the base point; over `O(1)` it fixes it.
See more: Schwede, Global homotopy theory, Construction 4.1.23 (pdf pp. 378-379).
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem semifreeLevelSpectrum_act_negPt :
    (semifreeLevelSpectrum (V := ⟨ℝ⟩) (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ))).act ⟨ℝ⟩ ⟨ℝ⟩
        (SemifreeLevel.unit (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ))) negPt ≠
      SemifreeLevel.unit (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ)) ∧
    (semifreeLevelSpectrum (V := ⟨ℝ⟩) (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ))).act ⟨ℝ⟩ ⟨ℝ⟩
        (SemifreeLevel.unit (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ))) negPt ≠
      (semifreeLevelSpectrum (V := ⟨ℝ⟩) (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ))).base ⟨ℝ⟩ ∧
    (semifreeLevelSpectrum (V := ⟨ℝ⟩) (MonoidHom.id (ℝ ≃ₗᵢ[ℝ] ℝ))).act ⟨ℝ⟩ ⟨ℝ⟩
        (SemifreeLevel.unit (MonoidHom.id (ℝ ≃ₗᵢ[ℝ] ℝ))) negPt =
      SemifreeLevel.unit (MonoidHom.id (ℝ ≃ₗᵢ[ℝ] ℝ)) :=
  ⟨act_negPt_trivial.2.1, act_negPt_trivial.2.2, act_negPt_orthogonal⟩

end SemifreeActionSanity
