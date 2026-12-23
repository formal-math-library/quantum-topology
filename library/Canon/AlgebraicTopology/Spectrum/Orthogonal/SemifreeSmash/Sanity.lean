import Canon.AlgebraicTopology.Spectrum.Orthogonal.SemifreeSmash

noncomputable section

namespace SemifreeSmashSanity

open CategoryTheory MonoidalCategory OrthogonalEmbeddingSpace OrthogonalSpectrum
open scoped OnePoint

local notation "O(" n ")" => Matrix.orthogonalGroup (Fin n) ℝ
/-- The based space `S⁰ = (ℝ⁰)⁺` with the trivial group acting, a library
representation sphere.
See more: Schwede, Global homotopy theory, Construction 4.1.23 (pdf p. 378).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
abbrev S0 : Under (𝟙_ (Action TopCat.{0} Unit)) := repSphere (1 : Unit →* O(0))

/-- The based space `S^1 = ℝ⁺` with the trivial group acting.
See more: Schwede, Global homotopy theory, Construction 4.1.23 (pdf p. 378).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
abbrev S1triv : Under (𝟙_ (Action TopCat.{0} Unit)) := repSphere (1 : Unit →* O(1))

/-- The based `O(1)`-space `S^1 = ℝ⁺`, `O(1) = {±1}` acting by the sign.
See more: Schwede, Global homotopy theory, Construction 4.1.23 (pdf p. 378).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
abbrev S1sign : Under (𝟙_ (Action TopCat.{0} O(1))) := repSphere (MonoidHom.id O(1))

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

/-- The identity isometry acts trivially on `O(V, W)`.
See more: Schwede, Global homotopy theory, Construction 4.1.23 (pdf p. 378).
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem precomp_one (z : OrthogonalEmbeddingSpace ℝ ℝ) : precomp 1 z = z := by
  induction z using OnePoint.rec with
  | infty => rfl
  | coe p => exact congrArg OnePoint.some (Subtype.ext (Prod.ext
      (ContinuousLinearMap.ext fun _ => rfl) rfl))

/-- Over the trivial group the quotient map `O(ℝ, ℝ) → O(ℝ, ℝ)/e` is injective.
See more: Schwede, Global homotopy theory, Construction 4.1.23 (pdf p. 379).
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem level_mk_injective {x y : OrthogonalEmbeddingSpace ℝ ℝ}
    (h : (Quot.mk _ x : SemifreeLevel ℝ (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ))) = Quot.mk _ y) : x = y :=
  congrArg (Quot.lift (r := orbitRel ℝ (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ))) _root_.id
    (fun z _ ⟨_, hg⟩ => hg ▸ (precomp_one z).symm)) h

/-- Over the trivial group (so acting trivially on a based space `A`), two points of
`O(ℝ, ℝ) × A` off the wedge have the same class in `O(ℝ, ℝ) ∧ A` only when they are equal
(`SmashRel` makes no other identification).
See more: Schwede, Global homotopy theory, Construction 4.1.23 (pdf p. 378).
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem smash_mk_injective {A : Under (𝟙_ (Action TopCat.{0} Unit))}
    {p q : OrthogonalEmbeddingSpace ℝ ℝ × A.right.V}
    (hp : ¬(p.1 = ∞ ∨ p.2 = SemifreeSmash.basePt A))
    (hq : ¬(q.1 = ∞ ∨ q.2 = SemifreeSmash.basePt A))
    (h : (Quot.mk _ p : SemifreeSmash ℝ (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ)) A) = Quot.mk _ q) :
    p = q := by
  classical
  have hF : ∀ r s, SmashRel ℝ (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ)) A r s →
      (if r.1 = ∞ ∨ r.2 = SemifreeSmash.basePt A then none else some r) =
        (if s.1 = ∞ ∨ s.2 = SemifreeSmash.basePt A then none else some s) := by
    intro r s hrs
    induction hrs using SmashRel.casesGenerators with
    | orbit g x a =>
      have h1 : precomp ((1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ)) g) x = x := precomp_one x
      have h2 : (A.right.ρ g).hom a = a := by
        rw [Subsingleton.elim g 1, map_one]
        rfl
      rw [h1, h2]
    | infty a => rw [if_pos (Or.inl rfl), if_pos (Or.inl rfl)]
    | base x => rw [if_pos (Or.inr rfl), if_pos (Or.inr rfl)]
  have h' := congrArg (Quot.lift _ hF) h
  change (if p.1 = ∞ ∨ p.2 = _ then none else some p) =
    (if q.1 = ∞ ∨ q.2 = _ then none else some q) at h'
  rw [if_neg hp, if_neg hq] at h'
  exact Option.some_injective _ h'

/-- `SemifreeSmash.basePt`, computed: the base point of the representation sphere `S^1` with the
sign action is `∞`, and it is not the point `1`.
See more: Schwede, Global homotopy theory, Construction 4.1.23 (pdf p. 378).
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem basePt_sign :
    SemifreeSmash.basePt S1sign = ULift.up ∞ ∧
      SemifreeSmash.basePt S1sign ≠ ULift.up (OnePoint.some fun _ => 1) :=
  ⟨rfl, fun h => OnePoint.coe_ne_infty _ (congrArg ULift.down h).symm⟩

/-- `SmashRel`, `SemifreeSmash`, computed: over `G = O(1)` acting on `S^1` by the sign and
trivially on `V = ℝ`, `[Id, 1] = [Id, −1]` in `O(ℝ, ℝ) ∧_{O(1)} S^1`. A reading that forms
`O(V, W)/G ∧ A` (forgetting the action on `A`) fails it.
See more: Schwede, Global homotopy theory, Construction 4.1.23 (pdf p. 378).
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem sign_collapses :
    (Quot.mk _ (OrthogonalEmbeddingSpace.id ℝ,
        (ULift.up (OnePoint.some fun _ => 1) : S1sign.right.V)) :
      SemifreeSmash ℝ (1 : O(1) →* (ℝ ≃ₗᵢ[ℝ] ℝ)) S1sign) =
    Quot.mk _ (OrthogonalEmbeddingSpace.id ℝ, ULift.up (OnePoint.some fun _ => -1)) := by
  have h := Quot.sound (r := SmashRel ℝ (1 : O(1) →* (ℝ ≃ₗᵢ[ℝ] ℝ)) S1sign)
    (.orbit (-1) (OrthogonalEmbeddingSpace.id ℝ) (ULift.up (OnePoint.some fun _ => 1)))
  rw [MonoidHom.one_apply, precomp_one] at h
  refine h.trans (congrArg (fun z => Quot.mk _ (OrthogonalEmbeddingSpace.id ℝ, z)) ?_)
  change ULift.up (OnePoint.some ((-(1 : Matrix (Fin 1) (Fin 1) ℝ)).mulVec fun _ => 1)) = _
  rw [Matrix.neg_mulVec, Matrix.one_mulVec]
  rfl

/-- `SmashRel`, `SemifreeSmash`, computed: over the trivial group (acting trivially on `S^1` and
on `V = ℝ`), `[Id, 1] ≠ [Id, −1]` in `O(ℝ, ℝ) ∧ S^1`. A reading that collapses every level to its
base point, or divides by `±1` on `A` whatever `G` is, fails it.
See more: Schwede, Global homotopy theory, Construction 4.1.23 (pdf p. 378).
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem trivial_no_collapse :
    (Quot.mk _ (OrthogonalEmbeddingSpace.id ℝ,
        (ULift.up (OnePoint.some fun _ => 1) : S1triv.right.V)) :
      SemifreeSmash ℝ (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ)) S1triv) ≠
    Quot.mk _ (OrthogonalEmbeddingSpace.id ℝ, ULift.up (OnePoint.some fun _ => -1)) := fun h => by
  have hne : ∀ t : ℝ, ¬((OrthogonalEmbeddingSpace.id ℝ = ∞) ∨
      (ULift.up (OnePoint.some fun _ => t) : S1triv.right.V) = SemifreeSmash.basePt S1triv) :=
    fun t h => h.elim (OnePoint.coe_ne_infty _) fun h =>
      OnePoint.coe_ne_infty _ (congrArg ULift.down h)
  have h' := congrArg (fun r => r.2.down) (smash_mk_injective (A := S1triv) (hne 1) (hne (-1)) h)
  have h'' := congrFun (OnePoint.coe_injective h') 0
  norm_num at h''

/-- `SemifreeSmash.base`, `SemifreeSmash.unit`, computed: over the trivial group `[Id, 1]` is not
the base point of `O(ℝ, ℝ) ∧ S^1`, while `[Id, ∞]` is.
See more: Schwede, Global homotopy theory, Construction 4.1.23 (pdf p. 379).
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem unit_ne_base :
    SemifreeSmash.unit (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ)) S1triv (ULift.up (OnePoint.some fun _ => 1)) ≠
      SemifreeSmash.base ℝ (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ)) S1triv ∧
    SemifreeSmash.unit (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ)) S1triv (ULift.up ∞) =
      SemifreeSmash.base ℝ (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ)) S1triv := by
  refine ⟨fun h => ?_, SemifreeSmash.unit_basePt⟩
  classical
  have hF : ∀ r s, SmashRel ℝ (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ)) S1triv r s →
      (r.1 = ∞ ∨ r.2 = SemifreeSmash.basePt S1triv) =
        (s.1 = ∞ ∨ s.2 = SemifreeSmash.basePt S1triv) := by
    intro r s hrs
    induction hrs using SmashRel.casesGenerators with
    | orbit g x a =>
      have h1 : precomp ((1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ)) g) x = x := precomp_one x
      have h2 : (S1triv.right.ρ g).hom a = a := by
        rw [Subsingleton.elim g 1, map_one]
        rfl
      rw [h1, h2]
    | infty a => exact propext ⟨fun _ => Or.inl rfl, fun _ => Or.inl rfl⟩
    | base x => exact propext ⟨fun _ => Or.inl rfl, fun _ => Or.inr rfl⟩
  have h' := congrArg (Quot.lift _ hF) h
  change (OrthogonalEmbeddingSpace.id ℝ = ∞ ∨ _ = _) = ((∞ : OrthogonalEmbeddingSpace ℝ ℝ) = ∞ ∨ _)
    at h'
  rcases h'.mpr (Or.inl rfl) with h | h
  · exact OnePoint.coe_ne_infty _ h
  · exact OnePoint.coe_ne_infty _ (congrArg ULift.down h)

/-- `SemifreeSmash.act`, `semifreeSmashSpectrum`, computed: over the trivial group, in level `ℝ`
of `F_{e,ℝ}S^1`, the action of `(−Id, 0)` moves `[Id, 1]` to `[(−Id, 0), 1]`, which is not
`[Id, 1]` (a reading in which `O` acts trivially on the levels fails it).
See more: Schwede, Global homotopy theory, Construction 4.1.23 (pdf pp. 378-379).
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem spectrum_act_negPt :
    (semifreeSmashSpectrum (V := ⟨ℝ⟩) (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ)) S1triv).act ⟨ℝ⟩ ⟨ℝ⟩
        (SemifreeSmash.unit (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ)) S1triv (ULift.up (OnePoint.some fun _ => 1)))
        negPt =
      Quot.mk _ (negPt, ULift.up (OnePoint.some fun _ => 1)) ∧
    (semifreeSmashSpectrum (V := ⟨ℝ⟩) (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ)) S1triv).act ⟨ℝ⟩ ⟨ℝ⟩
        (SemifreeSmash.unit (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ)) S1triv (ULift.up (OnePoint.some fun _ => 1)))
        negPt ≠
      SemifreeSmash.unit (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ)) S1triv
        (ULift.up (OnePoint.some fun _ => 1)) := by
  have h : (SemifreeSmash.unit (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ)) S1triv
      (ULift.up (OnePoint.some fun _ => 1))).act negPt =
        Quot.mk _ (negPt, ULift.up (OnePoint.some fun _ => 1)) := SemifreeSmash.unit_act _ _
  refine ⟨h, fun h' => negPt_ne_id ?_⟩
  have hne : ∀ x : OrthogonalEmbeddingSpace ℝ ℝ, x ≠ ∞ → ¬(x = ∞ ∨
      (ULift.up (OnePoint.some fun _ => 1) : S1triv.right.V) = SemifreeSmash.basePt S1triv) :=
    fun x hx h => h.elim hx fun h => OnePoint.coe_ne_infty _ (congrArg ULift.down h)
  exact congrArg Prod.fst (smash_mk_injective (hne _ (OnePoint.coe_ne_infty _))
    (hne _ (OnePoint.coe_ne_infty _)) (h.symm.trans h'))

/-- For `V = ℝ`, the level of `semifreeSmashSpectrum ρ A` at the zero inner product space
`PUnit` is a subsingleton: every point of the embedding space `OrthogonalEmbeddingSpace ℝ PUnit`
is the point at infinity, since `ℝ` does not embed isometrically into a zero space.
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem level_below_dim {G : Type} [Group G] (ρ : G →* (ℝ ≃ₗᵢ[ℝ] ℝ))
    (A : Under (𝟙_ (Action TopCat.{0} G))) :
    Subsingleton ((semifreeSmashSpectrum (V := ⟨ℝ⟩) ρ A).X ⟨PUnit⟩) := by
  have hx : ∀ x : OrthogonalEmbeddingSpace ℝ PUnit, x = ∞ := fun x => by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe p =>
      have h := p.2.1 1
      simp at h
  refine ⟨fun a b => ?_⟩
  obtain ⟨⟨x, a⟩⟩ := a
  obtain ⟨⟨y, b⟩⟩ := b
  rw [hx x, hx y]
  exact (Quot.sound (.infty a)).trans (Quot.sound (.infty b)).symm

/-- The based map `S⁰ → O(ℝ, ℝ)/e` onto the generator `[Id]`, `∞ ↦` the base point.
See more: Schwede, Global homotopy theory, Construction 4.1.23 (pdf p. 379).
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
def pointMap : S0.right.V →
    (semifreeLevelSpectrum (V := ⟨ℝ⟩) (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ))).X ⟨ℝ⟩ :=
  fun w => Option.elim w.down (SemifreeLevel.base ℝ (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ)))
    fun _ => SemifreeLevel.unit (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ))

/-- `pointMap` is continuous (`S⁰` is discrete).
See more: Schwede, Global homotopy theory, Construction 4.1.23 (pdf p. 379).
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem pointMap_continuous : Continuous pointMap :=
  have : DiscreteTopology S0.right.V :=
    (inferInstance : DiscreteTopology (ULift.{0} (OnePoint (Fin 0 → ℝ))))
  continuous_of_discreteTopology

/-- `pointMap` is a based `G`-map (`G` trivial).
See more: Schwede, Global homotopy theory, Construction 4.1.23 (pdf p. 379).
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem pointMap_equivariant (g : Unit) (a : S0.right.V) :
    pointMap ((S0.right.ρ g).hom a) =
      (semifreeLevelSpectrum (V := ⟨ℝ⟩) (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ))).act ⟨ℝ⟩ ⟨ℝ⟩
        (pointMap a) (LinearIsometryEquivCat.toOrthogonalEmbeddingCat.map
          (show (⟨ℝ⟩ : LinearIsometryEquivCat.{0}) ⟶ ⟨ℝ⟩ from
            (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ)) g)) := by
  have e1 : (S0.right.ρ g).hom a = a := by
    rw [Subsingleton.elim g 1, map_one]
    rfl
  have e2 : (LinearIsometryEquivCat.toOrthogonalEmbeddingCat.map
      (show (⟨ℝ⟩ : LinearIsometryEquivCat.{0}) ⟶ ⟨ℝ⟩ from (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ)) g) :
        OrthogonalEmbeddingSpace ℝ ℝ) = OrthogonalEmbeddingSpace.id ℝ :=
    LinearIsometryEquivCat.toOrthogonalEmbeddingCat.map_id _
  rw [e1]
  exact ((semifreeLevelSpectrum (V := ⟨ℝ⟩) (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ))).act_id ⟨ℝ⟩
    (pointMap a)).symm.trans (congrArg (fun z => (semifreeLevelSpectrum (V := ⟨ℝ⟩)
      (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ))).act ⟨ℝ⟩ ⟨ℝ⟩ (pointMap a) z) e2.symm)

/-- `BasedGMap`, nondegenerate: `pointMap` is a based continuous `G`-map `S⁰ → O(ℝ, ℝ)/e`, and
it is not constant (it hits the generator, which is not the base point).
See more: Schwede, Global homotopy theory, Construction 4.1.23 (pdf p. 378).
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
def pointGMap : BasedGMap (semifreeLevelSpectrum (V := ⟨ℝ⟩) (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ)))
    (V := ⟨ℝ⟩) (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ)) S0 :=
  ⟨pointMap, pointMap_continuous, rfl, pointMap_equivariant⟩

/-- `BasedGMap`, computed: `pointGMap` takes two values, the generator at `0` and the base point
at `∞`.
See more: Schwede, Global homotopy theory, Construction 4.1.23 (pdf p. 378).
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem pointGMap_nonconstant :
    pointGMap.1 (ULift.up ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ))) ≠
      pointGMap.1 (SemifreeSmash.basePt S0) := fun h =>
  OnePoint.coe_ne_infty _ (level_mk_injective h)

/-- `SemifreeSmash.lift`, `SemifreeSmash.liftHom`, computed: `f♭` of `pointMap` sends
`[(−Id, 0), 0] ∈ O(ℝ, ℝ) ∧ S⁰` to `[(−Id, 0)] ∈ O(ℝ, ℝ)/e`, which is not the generator
`pointMap 0 = [Id]`. A reading of `f♭(W)[x, a]` as `f(a)` (ignoring `x`), or as constant, fails.
See more: Schwede, Global homotopy theory, Construction 4.1.23 (pdf p. 379).
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem liftHom_moves :
    (SemifreeSmash.liftHom (semifreeLevelSpectrum (V := ⟨ℝ⟩) (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ)))
        pointMap pointMap_continuous rfl pointMap_equivariant).f ⟨ℝ⟩
        (Quot.mk _ (negPt, ULift.up ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ)))) =
      Quot.mk _ negPt ∧
    (SemifreeSmash.liftHom (semifreeLevelSpectrum (V := ⟨ℝ⟩) (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ)))
        pointMap pointMap_continuous rfl pointMap_equivariant).f ⟨ℝ⟩
        (Quot.mk _ (negPt, ULift.up ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ)))) ≠
      pointMap (ULift.up ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ))) := by
  have h : (SemifreeLevel.unit (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ))).act negPt = Quot.mk _ negPt :=
    SemifreeLevel.unit_act negPt
  exact ⟨h, fun h' => negPt_ne_id (level_mk_injective (h.symm.trans h'))⟩

/-- `semifreeSmashHomEquiv`, computed: the morphism that the bijection gives for `pointGMap` takes
the generator `[Id, 0]` of `F_{e,ℝ}S⁰` to `[Id]`, not to the base point; and the based map that
it gives back for that morphism is `pointMap` again.
See more: Schwede, Global homotopy theory, Construction 4.1.23 (pdf pp. 378-379).
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem homEquiv_symm_value :
    ((semifreeSmashHomEquiv (semifreeLevelSpectrum (V := ⟨ℝ⟩) (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ)))
        (V := ⟨ℝ⟩) (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ)) S0).symm pointGMap).f ⟨ℝ⟩
        (SemifreeSmash.unit (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ)) S0
          (ULift.up ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ)))) ≠
      SemifreeLevel.base ℝ (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ)) ∧
    ((semifreeSmashHomEquiv (semifreeLevelSpectrum (V := ⟨ℝ⟩) (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ)))
        (V := ⟨ℝ⟩) (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ)) S0) ((semifreeSmashHomEquiv
          (semifreeLevelSpectrum (V := ⟨ℝ⟩) (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ))) (V := ⟨ℝ⟩)
            (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ)) S0).symm pointGMap)).1 = pointMap := by
  have h1 : SemifreeSmash.lift (semifreeLevelSpectrum (V := ⟨ℝ⟩) (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ)))
      (W := ⟨ℝ⟩) pointMap rfl pointMap_equivariant
      (SemifreeSmash.unit (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ)) S0
        (ULift.up ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ)))) =
      SemifreeLevel.unit (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ)) :=
    SemifreeSmash.lift_unit _ pointMap rfl pointMap_equivariant _
  exact ⟨fun h => OnePoint.coe_ne_infty _ (level_mk_injective (h1.symm.trans h)),
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)⟩

/-- `SemifreeSmash.unit_equivariant`, applied: over `O(1)` acting on `S^1` by the sign and
trivially on `V = ℝ`, `[Id, −1] = ρ(−1) ∘ [Id, 1]`.
See more: Schwede, Global homotopy theory, Construction 4.1.23 (pdf p. 379).
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem unit_equivariant_sign :
    SemifreeSmash.unit (1 : O(1) →* (ℝ ≃ₗᵢ[ℝ] ℝ)) S1sign
        ((S1sign.right.ρ (-1)).hom (ULift.up (OnePoint.some fun _ => 1))) =
      (SemifreeSmash.unit (1 : O(1) →* (ℝ ≃ₗᵢ[ℝ] ℝ)) S1sign
        (ULift.up (OnePoint.some fun _ => 1))).act
        (LinearIsometryEquivCat.toOrthogonalEmbeddingCat.map
          (show (⟨ℝ⟩ : LinearIsometryEquivCat.{0}) ⟶ ⟨ℝ⟩ from
            (1 : O(1) →* (ℝ ≃ₗᵢ[ℝ] ℝ)) (-1)) : OrthogonalEmbeddingSpace ℝ ℝ) :=
  SemifreeSmash.unit_equivariant (V := ⟨ℝ⟩) (-1) _

/-- `SemifreeSmash.continuous_act`, applied: the action on `O(ℝ, ℝ) ∧_{O(1)} S^1` (sign action).
See more: Schwede, Global homotopy theory, Construction 4.1.23 (pdf pp. 378-379).
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem continuous_act_sign :
    Continuous fun p : SemifreeSmash ℝ (1 : O(1) →* (ℝ ≃ₗᵢ[ℝ] ℝ)) S1sign ×
      OrthogonalEmbeddingSpace ℝ ℝ => p.1.act p.2 :=
  SemifreeSmash.continuous_act

/-- Uniqueness of the lift for the trivial group and `S0`: a morphism from
`semifreeSmashSpectrum 1 S0` to `semifreeLevelSpectrum 1` that agrees with `pointMap` on the
unit `SemifreeSmash.unit` equals `SemifreeSmash.liftHom _ pointMap`.
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem liftHom_unique_point
    (φ : CoordinateFreeOrthogonalSpectrum.Hom (semifreeSmashSpectrum (V := ⟨ℝ⟩)
      (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ)) S0) (semifreeLevelSpectrum (V := ⟨ℝ⟩)
        (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ))))
    (h : ∀ a, φ.f ⟨ℝ⟩ (SemifreeSmash.unit (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ)) S0 a) = pointMap a) :
    φ = SemifreeSmash.liftHom _ pointMap pointMap_continuous rfl
      pointMap_equivariant :=
  SemifreeSmash.liftHom_unique _ _ _ _ _ φ h

/-- The lift of `pointMap` sends the image under `SemifreeSmash.unit` of the point `0` of
`S0` to `SemifreeLevel.unit`.
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem lift_unit_point :
    SemifreeSmash.lift (semifreeLevelSpectrum (V := ⟨ℝ⟩) (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ)))
        (W := ⟨ℝ⟩) pointMap rfl pointMap_equivariant
        (SemifreeSmash.unit (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ)) S0
          (ULift.up ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ)))) =
      SemifreeLevel.unit (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ)) :=
  SemifreeSmash.lift_unit _ pointMap rfl pointMap_equivariant _

/-- For the trivial `O(1)`-action and `S1sign`, the identity of `semifreeSmashSpectrum` equals
the morphism `SemifreeSmash.liftHom` induced by the unit map `SemifreeSmash.unit`.
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem liftHom_unique_sign :
    𝟙 (semifreeSmashSpectrum (V := ⟨ℝ⟩) (1 : O(1) →* (ℝ ≃ₗᵢ[ℝ] ℝ)) S1sign) =
      SemifreeSmash.liftHom _ (SemifreeSmash.unit (1 : O(1) →* (ℝ ≃ₗᵢ[ℝ] ℝ)) S1sign)
        (continuous_quot_mk.comp (continuous_const.prodMk continuous_id))
        SemifreeSmash.unit_basePt fun g a => SemifreeSmash.unit_equivariant (V := ⟨ℝ⟩) g a :=
  SemifreeSmash.liftHom_unique _ _ _ _ _ _ fun _ => rfl

/-- A computation of `SemifreeSmash.lift` applied to the unit map `SemifreeSmash.unit` of
`semifreeSmashSpectrum` for the trivial `O(1)`-action and `S1sign`; a companion to
`liftHom_unique_sign`.
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem lift_unit_sign :
    SemifreeSmash.lift (semifreeSmashSpectrum (V := ⟨ℝ⟩) (1 : O(1) →* (ℝ ≃ₗᵢ[ℝ] ℝ)) S1sign)
        (V := ⟨ℝ⟩) (W := ⟨ℝ⟩) (ρ := 1) (A := S1sign)
        (SemifreeSmash.unit (1 : O(1) →* (ℝ ≃ₗᵢ[ℝ] ℝ)) S1sign)
        SemifreeSmash.unit_basePt (fun g a => SemifreeSmash.unit_equivariant (V := ⟨ℝ⟩) g a)
        (SemifreeSmash.unit (1 : O(1) →* (ℝ ≃ₗᵢ[ℝ] ℝ)) S1sign
          (ULift.up (OnePoint.some fun _ => -1))) =
      SemifreeSmash.unit (1 : O(1) →* (ℝ ≃ₗᵢ[ℝ] ℝ)) S1sign (ULift.up (OnePoint.some fun _ => -1)) :=
  SemifreeSmash.lift_unit _ _ _ _ _

/-- `sphereZeroGenerator`, computed: for `G` trivial and `V = ℝ` it sends `0` to the generator
`[Id]` and `∞` to the base point, and these differ (a constant map fails it).
See more: Schwede, Global homotopy theory, Construction 4.1.23 (pdf p. 379).
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem sphereZeroGenerator_values :
    sphereZeroGenerator (V := ⟨ℝ⟩) (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ))
        (ULift.up ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ))) ≠
      sphereZeroGenerator (V := ⟨ℝ⟩) (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ)) (ULift.up ∞) := fun h =>
  OnePoint.coe_ne_infty _ (level_mk_injective h)

/-- `smashToLevel`, computed: `[(−Id, 0), 0] ∈ O(ℝ, ℝ) ∧ S⁰` goes to `[(−Id, 0)] ∈ O(ℝ, ℝ)/e`, not
to `[Id]`, and `[(−Id, 0), ∞]` goes to the base point.
See more: Schwede, Global homotopy theory, Construction 4.1.23 (pdf pp. 378-379).
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem smashToLevel_values :
    (smashToLevel (V := ⟨ℝ⟩) (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ))).f ⟨ℝ⟩
        (Quot.mk _ (negPt, ULift.up ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ)))) =
      Quot.mk _ negPt ∧
    (smashToLevel (V := ⟨ℝ⟩) (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ))).f ⟨ℝ⟩
        (Quot.mk _ (negPt, ULift.up ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ)))) ≠
      Quot.mk _ (OrthogonalEmbeddingSpace.id ℝ) ∧
    (smashToLevel (V := ⟨ℝ⟩) (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ))).f ⟨ℝ⟩
        (Quot.mk _ (negPt, ULift.up ∞)) = SemifreeLevel.base ℝ (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ)) := by
  have h : (SemifreeLevel.unit (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ))).act negPt = Quot.mk _ negPt :=
    SemifreeLevel.unit_act negPt
  exact ⟨h, fun h' => negPt_ne_id (level_mk_injective (h.symm.trans h')),
    SemifreeLevel.act_base negPt⟩

/-- `levelToSmash`, computed: `[(−Id, 0)] ∈ O(ℝ, ℝ)/e` goes to `[(−Id, 0), 0] ∈ O(ℝ, ℝ) ∧ S⁰`, which
is not the generator `[Id, 0]`.
See more: Schwede, Global homotopy theory, Construction 4.1.23 (pdf pp. 378-379).
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem levelToSmash_values :
    (levelToSmash (V := ⟨ℝ⟩) (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ))).f ⟨ℝ⟩ (Quot.mk _ negPt) =
      Quot.mk _ (negPt, ULift.up ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ))) ∧
    (levelToSmash (V := ⟨ℝ⟩) (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ))).f ⟨ℝ⟩ (Quot.mk _ negPt) ≠
      SemifreeSmash.unit (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ)) S0
        (ULift.up ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ))) := by
  have h : (SemifreeSmash.unit (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ)) S0
      (ULift.up ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ)))).act negPt =
        Quot.mk _ (negPt, ULift.up ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ))) :=
    SemifreeSmash.unit_act negPt _
  refine ⟨h, fun h' => negPt_ne_id ?_⟩
  have hne : ∀ x : OrthogonalEmbeddingSpace ℝ ℝ, x ≠ ∞ → ¬(x = ∞ ∨
      (ULift.up ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ)) : S0.right.V) =
        SemifreeSmash.basePt S0) :=
    fun x hx h => h.elim hx fun h => OnePoint.coe_ne_infty _ (congrArg ULift.down h)
  exact congrArg Prod.fst (smash_mk_injective (hne _ (OnePoint.coe_ne_infty _))
    (hne _ (OnePoint.coe_ne_infty _)) (h.symm.trans h'))

/-- `semifreeSmashSphereZeroIso`, computed: in level `ℝ` (trivial group) the isomorphism keeps
`[(−Id, 0), 0]` and `[Id, 0]` apart, and its inverse takes the image of `[(−Id, 0), 0]` back
to it.
See more: Schwede, Global homotopy theory, Construction 4.1.23 (pdf pp. 378-379).
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem sphereZeroIso_values :
    (semifreeSmashSphereZeroIso (V := ⟨ℝ⟩) (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ))).hom.f ⟨ℝ⟩
        (Quot.mk _ (negPt, ULift.up ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ)))) ≠
      (semifreeSmashSphereZeroIso (V := ⟨ℝ⟩) (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ))).hom.f ⟨ℝ⟩
        (Quot.mk _ (OrthogonalEmbeddingSpace.id ℝ,
          ULift.up ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ)))) ∧
    (semifreeSmashSphereZeroIso (V := ⟨ℝ⟩) (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ))).inv.f ⟨ℝ⟩
        ((semifreeSmashSphereZeroIso (V := ⟨ℝ⟩) (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ))).hom.f ⟨ℝ⟩
          (Quot.mk _ (negPt, ULift.up ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ))))) =
      Quot.mk _ (negPt, ULift.up ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ))) := by
  refine ⟨fun h => ?_, congrFun (congrArg (fun φ => CoordinateFreeOrthogonalSpectrum.Hom.f φ ⟨ℝ⟩)
    (semifreeSmashSphereZeroIso (V := ⟨ℝ⟩) (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ))).hom_inv_id) (Quot.mk _ (negPt, ULift.up ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ))))⟩
  have h1 : (SemifreeLevel.unit (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ))).act negPt = Quot.mk _ negPt :=
    SemifreeLevel.unit_act negPt
  have h2 : (SemifreeLevel.unit (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ))).act (OrthogonalEmbeddingSpace.id ℝ) =
      Quot.mk _ (OrthogonalEmbeddingSpace.id ℝ) :=
    SemifreeLevel.unit_act _
  exact negPt_ne_id (level_mk_injective (h1.symm.trans (h.trans h2)))

/-- `rhoPt`, `coordinateFreeLevelGSpace`, computed: for `G` the isometries of `ℝ` acting on
`V = ℝ` by themselves, the action of `−1` on `ev_{G,ℝ}(O(ℝ, −)/e)` sends the generator `[Id]` to
`[(−Id, 0)]`, which is not `[Id]` (a reading with `G` acting trivially on `X(V)` fails it).
See more: Schwede, Global homotopy theory, Construction 4.1.23 (pdf p. 378).
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem levelGSpace_neg :
    (((coordinateFreeLevelGSpace (V := ⟨ℝ⟩) (MonoidHom.id (ℝ ≃ₗᵢ[ℝ] ℝ))).obj
        (semifreeLevelSpectrum (V := ⟨ℝ⟩) (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ)))).right.ρ
        (LinearIsometryEquiv.neg ℝ)).hom (SemifreeLevel.unit (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ))) =
      Quot.mk _ negPt ∧
    (((coordinateFreeLevelGSpace (V := ⟨ℝ⟩) (MonoidHom.id (ℝ ≃ₗᵢ[ℝ] ℝ))).obj
        (semifreeLevelSpectrum (V := ⟨ℝ⟩) (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ)))).right.ρ
        (LinearIsometryEquiv.neg ℝ)).hom (SemifreeLevel.unit (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ))) ≠
      SemifreeLevel.unit (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ)) := by
  have h : (SemifreeLevel.unit (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ))).act
      (rhoPt (V := ⟨ℝ⟩) (MonoidHom.id (ℝ ≃ₗᵢ[ℝ] ℝ)) (LinearIsometryEquiv.neg ℝ)) =
        Quot.mk _ negPt :=
    (SemifreeLevel.unit_act _).trans (congrArg (Quot.mk _)
      ((comp_id' _).symm.trans (isometry_comp (V := ⟨ℝ⟩) (W := ⟨ℝ⟩) _ _)))
  exact ⟨h, fun h' => negPt_ne_id (level_mk_injective (h.symm.trans h'))⟩

/-- The morphism `S^1 → S^1` of based spaces (trivial group) constant at the base point.
See more: Schwede, Global homotopy theory, Construction 4.1.23 (pdf p. 378).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
def collapse : S1triv ⟶ S1triv :=
  Under.homMk
    { hom := TopCat.ofHom (ContinuousMap.const _ (ULift.up ∞))
      comm := fun _ => TopCat.ext fun _ => rfl }
    (Action.Hom.ext (TopCat.ext fun _ => rfl))

/-- `semifreeSmashMap`, `semifreeSmashFunctor`, computed: `F_{e,ℝ}` of the collapse `S^1 → S^1`
sends `[Id, 1]` to the base point, while `[Id, 1]` itself is not the base point (so `F_{e,ℝ}` of
the collapse is not the identity, as a reading of `F` on morphisms as the identity would have).
See more: Schwede, Global homotopy theory, Construction 4.1.23 (pdf pp. 378-379).
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem functor_collapse :
    ((semifreeSmashFunctor (V := ⟨ℝ⟩) (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ))).map collapse).f ⟨ℝ⟩
        (SemifreeSmash.unit (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ)) S1triv
          (ULift.up (OnePoint.some fun _ => 1))) =
      SemifreeSmash.base ℝ (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ)) S1triv ∧
    SemifreeSmash.unit (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ)) S1triv (ULift.up (OnePoint.some fun _ => 1)) ≠
      SemifreeSmash.base ℝ (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ)) S1triv :=
  ⟨(semifreeSmashMap_unit (V := ⟨ℝ⟩) (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ)) collapse _).trans
    SemifreeSmash.unit_basePt, unit_ne_base.1⟩

/-- `basedGMapEquiv`, computed: the morphism of based spaces that it gives for `pointGMap` takes
`0 ∈ S⁰` to the generator `[Id]`, not to the base point.
See more: Schwede, Global homotopy theory, Construction 4.1.23 (pdf p. 378).
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem basedGMapEquiv_value :
    (basedGMapEquiv (V := ⟨ℝ⟩) (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ))
        (semifreeLevelSpectrum (V := ⟨ℝ⟩) (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ))) S0
        pointGMap).right.hom.hom (ULift.up ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ))) ≠
      SemifreeLevel.base ℝ (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ)) := fun h =>
  OnePoint.coe_ne_infty _ (level_mk_injective h)

/-- `semifreeSmashAdjunction`, computed: the morphism `F_{e,ℝ}S⁰ → O(ℝ, −)/e` adjoint to the based
map `S⁰ → O(ℝ, ℝ)/e` onto the generator sends `[(−Id, 0), 0]` to `[(−Id, 0)]`, not to `[Id]`.
See more: Schwede, Global homotopy theory, Construction 4.1.23, (4.1.24) (pdf pp. 378-379).
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem adjunction_value :
    (((semifreeSmashAdjunction (V := ⟨ℝ⟩) (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ))).homEquiv S0
        (semifreeLevelSpectrum (V := ⟨ℝ⟩) (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ)))).symm
        (basedGMapEquiv (V := ⟨ℝ⟩) (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ))
          (semifreeLevelSpectrum (V := ⟨ℝ⟩) (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ))) S0 pointGMap)).f ⟨ℝ⟩
        (Quot.mk _ (negPt, ULift.up ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ)))) =
      Quot.mk _ negPt ∧
    (((semifreeSmashAdjunction (V := ⟨ℝ⟩) (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ))).homEquiv S0
        (semifreeLevelSpectrum (V := ⟨ℝ⟩) (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ)))).symm
        (basedGMapEquiv (V := ⟨ℝ⟩) (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ))
          (semifreeLevelSpectrum (V := ⟨ℝ⟩) (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ))) S0 pointGMap)).f ⟨ℝ⟩
        (Quot.mk _ (negPt, ULift.up ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ)))) ≠
      Quot.mk _ (OrthogonalEmbeddingSpace.id ℝ) := by
  have e : ((semifreeSmashAdjunction (V := ⟨ℝ⟩) (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ))).homEquiv S0
      (semifreeLevelSpectrum (V := ⟨ℝ⟩) (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ)))).symm
      (basedGMapEquiv (V := ⟨ℝ⟩) (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ))
        (semifreeLevelSpectrum (V := ⟨ℝ⟩) (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ))) S0 pointGMap) =
      (semifreeSmashHomEquiv (semifreeLevelSpectrum (V := ⟨ℝ⟩) (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ)))
        (V := ⟨ℝ⟩) (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ)) S0).symm pointGMap := by
    simp only [semifreeSmashAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
    exact congrArg (semifreeSmashHomEquiv (semifreeLevelSpectrum (V := ⟨ℝ⟩)
      (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ))) (V := ⟨ℝ⟩) (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ)) S0).symm
      (Equiv.symm_apply_apply _ pointGMap)
  rw [e]
  have h : (SemifreeLevel.unit (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ))).act negPt = Quot.mk _ negPt :=
    SemifreeLevel.unit_act negPt
  exact ⟨h, fun h' => negPt_ne_id (level_mk_injective (h.symm.trans h'))⟩

/-- `specialOrthogonal`, computed: `−Id` is not in `SO(ℝ)` (determinant `−1`) but is in `SO(ℝ²)`
(determinant `1`). This rules out readings of `SO(V)` that give the same answer in both
dimensions.
See more: Schwede, Global homotopy theory, Remark 4.1.25 (pdf p. 379).
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem specialOrthogonal_neg :
    LinearIsometryEquiv.neg ℝ ∉ specialOrthogonal ℝ ∧
      LinearIsometryEquiv.neg ℝ ∈ specialOrthogonal (EuclideanSpace ℝ (Fin 2)) := by
  constructor
  · intro h
    have h' : 0 < LinearMap.det
        ((LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ).toLinearEquiv : ℝ →ₗ[ℝ] ℝ) := h
    have e : ((LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ).toLinearEquiv : ℝ →ₗ[ℝ] ℝ) =
        (-1 : ℝ) • LinearMap.id := by ext; simp
    rw [e, LinearMap.det_smul, LinearMap.det_id] at h'
    norm_num at h'
  · show 0 < LinearMap.det ((LinearIsometryEquiv.neg ℝ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin 2)).toLinearEquiv : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] _)
    have e : ((LinearIsometryEquiv.neg ℝ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ]
        EuclideanSpace ℝ (Fin 2)).toLinearEquiv : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] _) =
        (-1 : ℝ) • LinearMap.id := by ext; simp
    rw [e, LinearMap.det_smul, LinearMap.det_id]
    norm_num

/-- The orthonormal basis `(1)` of `ℝ`, its standard orientation.
See more: Schwede, Global homotopy theory, Remark 4.1.25 (pdf p. 379).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
abbrev bR : OrthonormalBasis (Fin 1) ℝ ℝ := OrthonormalBasis.singleton (Fin 1) ℝ

/-- The point `(Id_ℝ, 0)` of `ξ(ℝ, ℝ)`.
See more: Schwede, Global homotopy theory, Construction 3.1.1 (pdf p. 246).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
def idP : OrthogonalComplementBundle ℝ ℝ :=
  ⟨(ContinuousLinearMap.id ℝ ℝ, 0), fun _ => rfl, fun _ => inner_zero_right _⟩

/-- Points of `ξ(ℝ, ℝ)` with the same oriented image have `φ(1)` of the same sign
(`orientationSign` relative to `(Id, 0)`, lifted to the oriented Grassmannian).
See more: Schwede, Global homotopy theory, Remark 4.1.25 (pdf p. 379).
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem oriented_sign_of_eq {p q : OrthogonalComplementBundle ℝ ℝ}
    (h : orientedImagePoint bR p = orientedImagePoint bR q) :
    (0 < inner ℝ (1 : ℝ) (p.1.1 1) ↔ 0 < inner ℝ (1 : ℝ) (q.1.1 1)) := by
  have h' := congrArg (fun z : OrientedGrassmannComplement ℝ 1 => Quot.lift
    (orientationSign bR idP) (fun v w h => orientationSign_resp bR idP v w h) z.1.1) h
  change orientationSign bR idP (frame bR p) = orientationSign bR idP (frame bR q) at h'
  unfold orientationSign at h'
  rw [Matrix.det_unique, Matrix.det_unique] at h'
  have hb : bR default = 1 := by
    show (OrthonormalBasis.singleton (Fin 1) ℝ) 0 = 1
    simp
  simp only [Matrix.of_apply] at h'
  change (0 < inner ℝ (idP.1.1 (bR default)) (p.1.1 (bR default))) =
    (0 < inner ℝ (idP.1.1 (bR default)) (q.1.1 (bR default))) at h'
  rw [hb] at h'
  exact Iff.of_eq h'

/-- `toOrientedGrassmannComplement`, `orientedImagePoint`, `frame`, `orientationSign`, computed:
over `SO(1)` the classes of `(Id, 0)` and `(−Id, 0)` in `O(ℝ, ℝ)/SO(1)` go to the two different
orientations of the line `ℝ` (while `toGrassmannComplement`, over `O(1)`, has
one class for both). A reading that forgets the orientation fails it.
See more: Schwede, Global homotopy theory, Remark 4.1.25 (pdf p. 379).
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem oriented_separates :
    toOrientedGrassmannComplement (W := ℝ) bR (Quot.mk _ (OrthogonalEmbeddingSpace.id ℝ)) ≠
      toOrientedGrassmannComplement (W := ℝ) bR (Quot.mk _ negPt) := fun h => by
  obtain ⟨q, hq, hq1⟩ : ∃ q : OrthogonalComplementBundle ℝ ℝ,
      negPt = OnePoint.some q ∧ q.1.1 1 = -1 := ⟨_, rfl, rfl⟩
  rw [hq] at h
  have h' := oriented_sign_of_eq (p := idP) (q := q) (OnePoint.coe_injective
    (h : OnePoint.some (orientedImagePoint bR idP) = OnePoint.some (orientedImagePoint bR q)))
  rw [hq1] at h'
  have h1 : (0 : ℝ) < inner ℝ (1 : ℝ) (idP.1.1 1) := by
    change (0 : ℝ) < inner ℝ (1 : ℝ) (1 : ℝ)
    simp
  have h2 := h'.mp h1
  simp at h2
  norm_num at h2

/-- `toOrientedGrassmannComplement_injective`, applied: `V = ℝ` with its orientation, `W = ℝ²`.
See more: Schwede, Global homotopy theory, Remark 4.1.25 (pdf p. 379).
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem oriented_injective_plane :
    Function.Injective (toOrientedGrassmannComplement (W := EuclideanSpace ℝ (Fin 2)) bR) :=
  toOrientedGrassmannComplement_injective bR

/-- `toOrientedGrassmannComplement_surjective`, `toOrientedGrassmannComplement_bijective`,
applied: `V = ℝ` with its orientation, `W = ℝ²`: `O(ℝ, ℝ²)/SO(1)` is, as a set, the Thom space of
the complement of the tautological line bundle over the oriented lines of `ℝ²` (the level `ℝ²`
of `F_{SO(1),ν_1}`, compared with the level of `MTSO(1)`).
See more: Schwede, Global homotopy theory, Remark 4.1.25 (pdf p. 379).
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem oriented_bijective_plane :
    Function.Surjective (toOrientedGrassmannComplement (W := EuclideanSpace ℝ (Fin 2)) bR) ∧
      Function.Bijective (toOrientedGrassmannComplement (W := EuclideanSpace ℝ (Fin 2)) bR) :=
  ⟨toOrientedGrassmannComplement_surjective bR, toOrientedGrassmannComplement_bijective bR⟩

section SignRepresentation

/-- The scalar of an orthogonal `1 × 1` matrix. -/
def scalar (g : O(1)) : ℝ :=
  (g : Matrix (Fin 1) (Fin 1) ℝ) 0 0

theorem scalar_mul (g h : O(1)) : scalar (g * h) = scalar g * scalar h := by
  simp [scalar, Matrix.mul_apply]

theorem scalar_eq_one_or (g : O(1)) : scalar g = 1 ∨ scalar g = -1 := by
  have h := congrFun (congrFun (Matrix.mem_orthogonalGroup_iff (n := Fin 1) (R := ℝ) |>.1 g.2) 0) 0
  simp [Matrix.mul_apply] at h
  exact mul_self_eq_one_iff.1 h

/-- The sign representation of `O(1) = {±1}` on the line. -/
def signRep : O(1) →* (ℝ ≃ₗᵢ[ℝ] ℝ) where
  toFun g := if scalar g = 1 then 1 else LinearIsometryEquiv.neg ℝ
  map_one' := by simp [scalar]
  map_mul' g h := by
    refine LinearIsometryEquiv.ext fun x => ?_
    rcases scalar_eq_one_or g with hg | hg <;> rcases scalar_eq_one_or h with hh | hh <;>
      norm_num [scalar_mul, hg, hh]

theorem signRep_apply (g : O(1)) (t : ℝ) : signRep g t = scalar g * t := by
  rcases scalar_eq_one_or g with hg | hg <;> norm_num [signRep, hg]

/-- The product of the slope of an embedding of the line with a point of the sphere, and `none`
on the wedge. -/
def slopeProduct (p : OrthogonalEmbeddingSpace ℝ ℝ × S1sign.right.V) : Option ℝ :=
  Option.elim p.1 none fun q => Option.elim p.2.down none fun v => some (q.1.1 1 * v 0)

/-- `SmashRel` balances a representation on `V` against the action on `A`: the slope product
is invariant. -/
theorem slopeProduct_eq_of_smashRel {r s : OrthogonalEmbeddingSpace ℝ ℝ × S1sign.right.V}
    (h : SmashRel ℝ signRep S1sign r s) : slopeProduct r = slopeProduct s := by
  induction h using SmashRel.casesGenerators with
  | orbit g x a =>
    induction x using OnePoint.rec with
    | infty => rfl
    | coe q =>
      obtain ⟨a⟩ := a
      induction a using OnePoint.rec with
      | infty => rfl
      | coe v =>
        change some (q.1.1 (signRep g 1) * v 0) =
          some (q.1.1 1 * ((g : Matrix (Fin 1) (Fin 1) ℝ).mulVec v) 0)
        rw [signRep_apply, mul_one, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
          show scalar g = scalar g • (1 : ℝ) by simp, map_smul, smul_eq_mul]
        simp only [scalar]
        congr 1
        ring
  | infty a => rfl
  | base x => induction x using OnePoint.rec <;> rfl

/-- `SmashRel` for the sign representation on `V = ℝ` and the sign action on `S^1`:
`[-Id, 1] = [Id, -1]`. Forgetting the representation on `V` would give `[-Id, 1] = [-Id, -1]`
instead. -/
theorem smashRel_signRep_identifies :
    (Quot.mk _ (negPt, (ULift.up (OnePoint.some fun _ => 1) : S1sign.right.V)) :
      SemifreeSmash ℝ signRep S1sign) =
    Quot.mk _ (OrthogonalEmbeddingSpace.id ℝ, ULift.up (OnePoint.some fun _ => -1)) := by
  have hg : signRep (-1) = LinearIsometryEquiv.neg ℝ := by
    have : scalar (-1) ≠ 1 := by
      change (-(1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0 ≠ 1
      norm_num
    simp [signRep, this]
  have h := Quot.sound (r := SmashRel ℝ signRep S1sign)
    (.orbit (-1) (OrthogonalEmbeddingSpace.id ℝ) (ULift.up (OnePoint.some fun _ => 1)))
  rw [hg] at h
  refine h.trans (congrArg (fun z => Quot.mk _ (OrthogonalEmbeddingSpace.id ℝ, z)) ?_)
  change ULift.up (OnePoint.some ((-(1 : Matrix (Fin 1) (Fin 1) ℝ)).mulVec fun _ => 1)) = _
  rw [Matrix.neg_mulVec, Matrix.one_mulVec]
  rfl

/-- `SmashRel` for the sign representation keeps `[Id, 1]` and `[Id, -1]` apart, although they
agree when `O(1)` acts trivially on the line. -/
theorem smashRel_signRep_separates :
    (Quot.mk _ (OrthogonalEmbeddingSpace.id ℝ,
        (ULift.up (OnePoint.some fun _ => 1) : S1sign.right.V)) :
      SemifreeSmash ℝ signRep S1sign) ≠
    Quot.mk _ (OrthogonalEmbeddingSpace.id ℝ, ULift.up (OnePoint.some fun _ => -1)) := fun h => by
  have h' := congrArg (Quot.lift slopeProduct fun _ _ => slopeProduct_eq_of_smashRel) h
  have h'' : (1 : ℝ) * 1 = 1 * -1 := Option.some_injective _ h'
  norm_num at h''

end SignRepresentation

end SemifreeSmashSanity
