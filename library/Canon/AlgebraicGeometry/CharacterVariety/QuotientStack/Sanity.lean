import Canon.AlgebraicGeometry.CharacterVariety.QuotientStack
import Canon.Models.AdditiveGroupFunctor
import Canon.Models.AdditiveGroupSheaf
import Canon.AlgebraicTopology.FundamentalGroupoid.Circle

universe u

open CategoryTheory Opposite

namespace CharacterQuotientStackTests

open AlgebraicGeometry AlgebraicGeometry.Space

attribute [local instance] conjMulAction trivialTorsorAct

/-- A morphism `ofRep ρ ⟶ ofRep σ` yields a conjugating element: `h · σ = ρ` for some `h`; so
points of non-conjugate representations are not isomorphic.
See more: Brochier, Jordan, Snyder, On dualizability of braided tensor categories, §1.5.2,
unnumbered, pdf p. 15.
Catalogue: qt-def-g-character-stack-ch-g-x. -/
theorem exists_smul_eq_of_hom {k : CommRingCat.{u}} {Γ : Type u} [Group Γ]
    {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} {A : CommAlgCat.{u} k}
    {ρ σ : (representations Γ G).obj A}
    (f : Prestack.QuotientStack.Hom (ofRep ρ) (ofRep σ)) : ∃ h : G.obj A, h • σ = ρ := by
  let e : (ofRep ρ).tot.obj A := ((1 : G.obj A), 𝟙 A)
  have hp : (ofRep σ).proj.app A (f.hom.app A e) = (ofRep ρ).proj.app A e :=
    ConcreteCategory.congr_hom (NatTrans.congr_app f.hom_proj A) e
  have hm : (ofRep σ).map.app A (f.hom.app A e) = (ofRep ρ).map.app A e :=
    ConcreteCategory.congr_hom (NatTrans.congr_app f.hom_map A) e
  obtain ⟨⟨h, x⟩, hq⟩ : ∃ q : G.obj A × (A ⟶ A), f.hom.app A e = q := ⟨_, rfl⟩
  rw [hq] at hp hm
  change x = 𝟙 A at hp
  change h • (representations Γ G).map x σ = (1 : G.obj A) • (representations Γ G).map (𝟙 A) ρ
    at hm
  rw [hp, CategoryTheory.Functor.map_id, one_smul] at hm
  exact ⟨h, hm⟩

/-- The ground ring `ℚ`.
See more: Brochier, Jordan, Snyder, On dualizability of braided tensor categories, §1.5.2,
unnumbered, pdf p. 15.
Catalogue: qt-def-g-character-stack-ch-g-x. -/
abbrev kQ : CommRingCat.{0} := CommRingCat.of ℚ

/-- The test algebra `ℚ` over `ℚ`.
See more: Brochier, Jordan, Snyder, On dualizability of braided tensor categories, §1.5.2,
unnumbered, pdf p. 15.
Catalogue: qt-def-g-character-stack-ch-g-x. -/
abbrev AQ : CommAlgCat.{0} kQ := CommAlgCat.of ℚ ℚ

/-- The constant group functor at the non-abelian group `S₃ = Perm (Fin 3)`.
See more: Brochier, Jordan, Snyder, On dualizability of braided tensor categories, §1.5.2,
unnumbered, pdf p. 15.
Catalogue: qt-def-g-character-stack-ch-g-x. -/
abbrev S3 : CommAlgCat.{0} kQ ⥤ GrpCat.{0} :=
  (Functor.const _).obj (GrpCat.of (Equiv.Perm (Fin 3)))

/-- `ℤ = π₁(S¹)`, written multiplicatively.
See more: Brochier, Jordan, Snyder, On dualizability of braided tensor categories, §1.5.2,
unnumbered, pdf p. 15.
Catalogue: qt-def-g-character-stack-ch-g-x. -/
abbrev Zm : Type := Multiplicative ℤ

/-- The representation `ρ : ℤ → S₃` sending the generator to the transposition `(0 1)`.
See more: Brochier, Jordan, Snyder, On dualizability of braided tensor categories, §1.5.2,
unnumbered, pdf p. 15.
Catalogue: qt-def-g-character-stack-ch-g-x. -/
def rho : (representations Zm S3).obj AQ :=
  zpowersHom (Equiv.Perm (Fin 3)) (Equiv.swap 0 1)

/-- The 3-cycle `c = (0 1)(1 2) : 0 ↦ 1 ↦ 2 ↦ 0`, a conjugating element.
See more: Brochier, Jordan, Snyder, On dualizability of braided tensor categories, §1.5.2,
unnumbered, pdf p. 15.
Catalogue: qt-def-g-character-stack-ch-g-x. -/
def cyc : S3.obj AQ := show Equiv.Perm (Fin 3) from Equiv.swap 0 1 * Equiv.swap 1 2

/-- The transposition `(0 1)` as an element of `S₃`.
See more: Brochier, Jordan, Snyder, On dualizability of braided tensor categories, §1.5.2,
unnumbered, pdf p. 15.
Catalogue: qt-def-g-character-stack-ch-g-x. -/
def tr01 : S3.obj AQ := show Equiv.Perm (Fin 3) from Equiv.swap 0 1

/-- The trivial representation `ℤ → S₃`.
See more: Brochier, Jordan, Snyder, On dualizability of braided tensor categories, §1.5.2,
unnumbered, pdf p. 15.
Catalogue: qt-def-g-character-stack-ch-g-x. -/
def triv : (representations Zm S3).obj AQ := show Zm →* Equiv.Perm (Fin 3) from 1

/-- `conjMulAction` computed: `(c · ρ)(1) = c (0 1) c⁻¹ = (c 0  c 1) = (1 2)`. The reading
`g · ρ = g⁻¹ ρ g` would give `(2 0)`, the trivial action `(0 1)`.
See more: Brochier, Jordan, Snyder, On dualizability of braided tensor categories, §1.5.2,
unnumbered, pdf p. 15.
Catalogue: qt-def-g-character-stack-ch-g-x. -/
theorem conj_rho_apply :
    (show Zm →* Equiv.Perm (Fin 3) from cyc • rho) (Multiplicative.ofAdd 1) = Equiv.swap 1 2 := by
  show (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) *
      (zpowersHom (Equiv.Perm (Fin 3)) (Equiv.swap 0 1)) (Multiplicative.ofAdd 1) *
      (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3))⁻¹ = Equiv.swap 1 2
  rw [zpowersHom_apply, toAdd_ofAdd, zpow_one]
  decide

/-- Non-example: the conjugation action is not trivial: `c · ρ ≠ ρ`.
See more: Brochier, Jordan, Snyder, On dualizability of braided tensor categories, §1.5.2,
unnumbered, pdf p. 15.
Catalogue: qt-def-g-character-stack-ch-g-x. -/
theorem conj_rho_ne : cyc • rho ≠ rho := by
  intro h
  have h1 := conj_rho_apply
  rw [h] at h1
  revert h1
  show (zpowersHom (Equiv.Perm (Fin 3)) (Equiv.swap 0 1)) (Multiplicative.ofAdd 1) ≠
    Equiv.swap 1 2
  rw [zpowersHom_apply, toAdd_ofAdd, zpow_one]
  decide

/-- `ρ` is not the trivial representation.
See more: Brochier, Jordan, Snyder, On dualizability of braided tensor categories, §1.5.2,
unnumbered, pdf p. 15.
Catalogue: qt-def-g-character-stack-ch-g-x. -/
theorem rho_ne_triv : rho ≠ triv := by
  intro h
  have h1 := congrArg (fun r : Zm →* Equiv.Perm (Fin 3) => r (Multiplicative.ofAdd 1)) h
  revert h1
  show (zpowersHom (Equiv.Perm (Fin 3)) (Equiv.swap 0 1)) (Multiplicative.ofAdd 1) ≠ 1
  rw [zpowersHom_apply, toAdd_ofAdd, zpow_one]
  decide

/-- `ofRep` at `ℚ`: the point of the trivial representation and the point of `ρ` are points of
the quotient prestack of `R_{S₃}(ℤ)` by conjugation with no morphism between them, since `ρ` is not
conjugate to the trivial representation. A reading without the conjugation condition on maps (any
map of torsors over `Spec ℚ`) fails here.
See more: Brochier, Jordan, Snyder, On dualizability of braided tensor categories, §1.5.2,
unnumbered, pdf p. 15.
Catalogue: qt-def-g-character-stack-ch-g-x. -/
theorem isEmpty_hom_one_rho : IsEmpty (ofRep triv ⟶ ofRep rho) := by
  refine ⟨fun f => ?_⟩
  obtain ⟨h, hh⟩ := exists_smul_eq_of_hom (ρ := triv) (σ := rho) f
  apply rho_ne_triv
  have h2 : rho = h⁻¹ • triv := by
    rw [← hh, inv_smul_smul]
  rw [h2]
  refine MonoidHom.ext fun γ => ?_
  show h⁻¹ * (1 : S3.obj AQ) * h⁻¹⁻¹ = (1 : S3.obj AQ)
  rw [mul_one, inv_inv, inv_mul_cancel]

/-- `ofRepIso`: the points of `ρ` and of its conjugate `c · ρ` are isomorphic points of the
quotient prestack at `ℚ`, although `c · ρ ≠ ρ` (`conj_rho_ne`).
See more: Brochier, Jordan, Snyder, On dualizability of braided tensor categories, §1.5.2,
unnumbered, pdf p. 15.
Catalogue: qt-def-g-character-stack-ch-g-x. -/
theorem nonempty_iso_rho_conj : Nonempty (ofRep rho ≅ ofRep (cyc • rho)) :=
  ⟨ofRepIso cyc rfl⟩

/-- `ofRepIso` computed: its inverse, the morphism of `c⁻¹`, sends `(1, id)` to `(c, id)`; an
inverse read as the same map as the forward morphism would give `c⁻¹ = (1 2)(0 1) ≠ c`.
See more: Brochier, Jordan, Snyder, On dualizability of braided tensor categories, §1.5.2,
unnumbered, pdf p. 15.
Catalogue: qt-def-g-character-stack-ch-g-x. -/
theorem ofRepIso_inv_apply_one :
    (show S3.obj AQ × (AQ ⟶ AQ) from
      ((ofRepIso (ρ := rho) cyc rfl).inv.hom.app AQ (show (ofRep (cyc • rho)).tot.obj AQ from
        ((1 : S3.obj AQ), 𝟙 AQ)))).1 =
      (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) := by
  have key : (1 : Equiv.Perm (Fin 3)) * (Equiv.swap 0 1 * Equiv.swap 1 2)⁻¹⁻¹ =
      Equiv.swap 0 1 * Equiv.swap 1 2 := by
    decide
  exact key

/-- `ofRepHom` computed: the morphism of `c` sends `(1, id)` to `(c⁻¹, id) = ((1 2)(0 1), id)`.
The reading `(h, x) ↦ (h x_*(g), x)` would give `c`.
See more: Brochier, Jordan, Snyder, On dualizability of braided tensor categories, §1.5.2,
unnumbered, pdf p. 15.
Catalogue: qt-def-g-character-stack-ch-g-x. -/
theorem ofRepHom_apply_one :
    (show S3.obj AQ × (AQ ⟶ AQ) from
      ((ofRepHom (ρ := rho) cyc rfl).hom.app AQ (show (ofRep rho).tot.obj AQ from
        ((1 : S3.obj AQ), 𝟙 AQ)))).1 =
      (Equiv.swap 1 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) := by
  show (1 : Equiv.Perm (Fin 3)) * (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3))⁻¹ =
    Equiv.swap 1 2 * Equiv.swap 0 1
  decide

/-- `ofRep` computed: the equivariant map of the point of `ρ` sends `(c, id)` to `c · ρ`, whose
value at the generator is `(1 2)`. A reading that forgets the torsor coordinate (`(g, x) ↦ x_*ρ`)
gives `(0 1)`.
See more: Brochier, Jordan, Snyder, On dualizability of braided tensor categories, §1.5.2,
unnumbered, pdf p. 15.
Catalogue: qt-def-g-character-stack-ch-g-x. -/
theorem ofRep_map_apply :
    (show Zm →* Equiv.Perm (Fin 3) from (ofRep rho).map.app AQ
      (show (ofRep rho).tot.obj AQ from (cyc, 𝟙 AQ))) (Multiplicative.ofAdd 1) =
      Equiv.swap 1 2 := by
  show (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) *
      (zpowersHom (Equiv.Perm (Fin 3)) (Equiv.swap 0 1)) (Multiplicative.ofAdd 1) *
      (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3))⁻¹ = Equiv.swap 1 2
  rw [zpowersHom_apply, toAdd_ofAdd, zpow_one]
  decide

/-- The point functor `Spec ℚ`, constant at one point.
See more: Brochier, Jordan, Snyder, On dualizability of braided tensor categories, §1.5.2,
unnumbered, pdf p. 15.
Catalogue: qt-def-g-character-stack-ch-g-x. -/
abbrev ptQ : CommAlgCat.{0} kQ ⥤ Type := (Functor.const _).obj PUnit

/-- `trivialTorsor` computed: over the one-point functor its `ℚ`-points are `S₃ × pt`, six of
them. A reading whose total space is the base alone gives one.
See more: Brochier, Jordan, Snyder, On dualizability of braided tensor categories, §1.5.2,
unnumbered, pdf p. 15.
Catalogue: qt-def-g-character-stack-ch-g-x. -/
theorem card_trivialTorsor : Nat.card ((trivialTorsor S3 ptQ).obj AQ) = 6 := by
  show Nat.card (Equiv.Perm (Fin 3) × PUnit) = 6
  rw [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin,
    Nat.card_unique]
  rfl

/-- `trivialTorsorAct` computed: `G` acts by left multiplication, `(0 1) · (c, ∗) = ((0 1) c, ∗)`,
the permutation `(1 2)` here; right multiplication `c (0 1)` would give `(0 2)`.
See more: Brochier, Jordan, Snyder, On dualizability of braided tensor categories, §1.5.2,
unnumbered, pdf p. 15.
Catalogue: qt-def-g-character-stack-ch-g-x. -/
theorem trivialTorsorAct_apply :
    (show Equiv.Perm (Fin 3) × PUnit from
      tr01 •
        (show (trivialTorsor S3 ptQ).obj AQ from (cyc, PUnit.unit))).1 = Equiv.swap 1 2 := by
  have key : (Equiv.swap 0 1 * (Equiv.swap 0 1 * Equiv.swap 1 2) : Equiv.Perm (Fin 3)) =
      Equiv.swap 1 2 := by
    decide
  exact key

/-- The functor constant at the two-point set `Bool`, a base with two points over `ℚ`.
See more: Brochier, Jordan, Snyder, On dualizability of braided tensor categories, §1.5.2,
unnumbered, pdf p. 15.
Catalogue: qt-def-g-character-stack-ch-g-x. -/
abbrev boolQ : CommAlgCat.{0} kQ ⥤ Type := (Functor.const _).obj Bool

/-- `trivialTorsorProj`: over the two-point base `Bool`, `G(ℚ)` acts simply transitively on each
fibre of the projection of the trivial torsor `S₃ × Bool` (a point over `b` is reached from any
other point over `b` by exactly one `g`). The reading that projects to the group coordinate fails
it: `(1, true)` and `(1, false)` would lie in one fibre, and no `g` moves one to the other.
See more: Brochier, Jordan, Snyder, On dualizability of braided tensor categories, §1.5.2,
unnumbered, pdf p. 15.
Catalogue: qt-def-g-character-stack-ch-g-x. -/
theorem trivialTorsorProj_fibre (e e' : (trivialTorsor S3 boolQ).obj AQ)
    (he : (trivialTorsorProj S3 boolQ).app AQ e = (trivialTorsorProj S3 boolQ).app AQ e') :
    ∃! g : S3.obj AQ, g • e = e' := by
  obtain ⟨a, x⟩ := e
  obtain ⟨b, y⟩ := e'
  refine ⟨b * a⁻¹, Prod.ext (show b * a⁻¹ * a = b by group) he, fun g hg => ?_⟩
  have h1 : g * a = b := congrArg Prod.fst hg
  rw [← h1]
  group

/-- `trivialTorsorProj` separates the fibres: `(1, true)` and `(1, false)` of `S₃ × Bool` lie
over different points, and no `g ∈ S₃` moves one to the other (the projection to the group
coordinate would put them in one fibre, against `trivialTorsorProj_fibre`).
See more: Brochier, Jordan, Snyder, On dualizability of braided tensor categories, §1.5.2,
unnumbered, pdf p. 15.
Catalogue: qt-def-g-character-stack-ch-g-x. -/
theorem trivialTorsorProj_true_ne_false :
    (trivialTorsorProj S3 boolQ).app AQ (show (trivialTorsor S3 boolQ).obj AQ from (1, true)) ≠
      (trivialTorsorProj S3 boolQ).app AQ (show (trivialTorsor S3 boolQ).obj AQ from (1, false)) ∧
      ¬ ∃ g : S3.obj AQ,
        g • (show (trivialTorsor S3 boolQ).obj AQ from (1, true)) = (1, false) := by
  refine ⟨fun h => absurd (show true = false from h) (by decide), ?_⟩
  rintro ⟨g, hg⟩
  exact absurd (show true = false from congrArg Prod.snd hg) (by decide)

/-- `F₂ = π₁` of the punctured torus, free on two generators `a = of 0`, `b = of 1`.
See more: Brochier, Jordan, Snyder, On dualizability of braided tensor categories, §1.5.2,
unnumbered, pdf p. 15.
Catalogue: qt-def-g-character-stack-ch-g-x. -/
abbrev F2 : Type := FreeGroup (Fin 2)

/-- The representation `a ↦ (0 1)`, `b ↦ (1 2)` of `F₂` in `S₃` (non-commuting images).
See more: Brochier, Jordan, Snyder, On dualizability of braided tensor categories, §1.5.2,
unnumbered, pdf p. 15.
Catalogue: qt-def-g-character-stack-ch-g-x. -/
def rhoT : (representations F2 S3).obj AQ :=
  show F2 →* Equiv.Perm (Fin 3) from FreeGroup.lift ![Equiv.swap 0 1, Equiv.swap 1 2]

/-- The representation `a ↦ (0 1)`, `b ↦ (0 1)` of `F₂` in `S₃` (commuting images).
See more: Brochier, Jordan, Snyder, On dualizability of braided tensor categories, §1.5.2,
unnumbered, pdf p. 15.
Catalogue: qt-def-g-character-stack-ch-g-x. -/
def sigmaT : (representations F2 S3).obj AQ :=
  show F2 →* Equiv.Perm (Fin 3) from FreeGroup.lift ![Equiv.swap 0 1, Equiv.swap 0 1]

/-- On the punctured torus (`S₃²/S₃`), the points of `σ` (commuting images) and of `ρ`
(non-commuting images) have no morphism between them in the quotient prestack at `ℚ`: no element
of `S₃` conjugates the pair `((0 1), (1 2))` of images of `ρ` to the commuting pair of images
of `σ`.
See more: Brochier, Jordan, Snyder, On dualizability of braided tensor categories, §1.5.2,
unnumbered, pdf p. 15.
Catalogue: qt-def-g-character-stack-ch-g-x. -/
theorem isEmpty_hom_sigmaT_rhoT : IsEmpty (ofRep sigmaT ⟶ ofRep rhoT) := by
  refine ⟨fun f => ?_⟩
  obtain ⟨h, hh⟩ := exists_smul_eq_of_hom (ρ := sigmaT) (σ := rhoT) f
  have ha := congrArg (fun r : F2 →* Equiv.Perm (Fin 3) => r (FreeGroup.of 0)) hh
  have hb := congrArg (fun r : F2 →* Equiv.Perm (Fin 3) => r (FreeGroup.of 1)) hh
  have key : ∀ g : Equiv.Perm (Fin 3), g * Equiv.swap 0 1 * g⁻¹ = Equiv.swap 0 1 →
      g * Equiv.swap 1 2 * g⁻¹ = Equiv.swap 0 1 → False := by
    decide
  let p : Equiv.Perm (Fin 3) := h
  refine key p ?_ ?_
  · change p * (FreeGroup.lift ![Equiv.swap 0 1, Equiv.swap 1 2] (FreeGroup.of 0)) * p⁻¹ =
      FreeGroup.lift ![Equiv.swap 0 1, Equiv.swap 0 1] (FreeGroup.of 0) at ha
    simpa only [FreeGroup.lift_apply_of, Matrix.cons_val_zero] using ha
  · change p * (FreeGroup.lift ![Equiv.swap 0 1, Equiv.swap 1 2] (FreeGroup.of 1)) * p⁻¹ =
      FreeGroup.lift ![Equiv.swap 0 1, Equiv.swap 0 1] (FreeGroup.of 1) at hb
    simpa only [FreeGroup.lift_apply_of, Matrix.cons_val_one, Matrix.cons_val_fin_one] using hb

/-- On the punctured torus, conjugating `ρ` by `c` gives an isomorphic point with different
values: `(c · ρ)(a) = (1 2) ≠ (0 1) = ρ(a)`.
See more: Brochier, Jordan, Snyder, On dualizability of braided tensor categories, §1.5.2,
unnumbered, pdf p. 15.
Catalogue: qt-def-g-character-stack-ch-g-x. -/
theorem torus_conj_iso_ne :
    Nonempty (ofRep rhoT ≅ ofRep (cyc • rhoT)) ∧ cyc • rhoT ≠ rhoT := by
  refine ⟨⟨ofRepIso cyc rfl⟩, fun h => ?_⟩
  have ha := congrArg (fun r : F2 →* Equiv.Perm (Fin 3) => r (FreeGroup.of 0)) h
  change (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) *
      (FreeGroup.lift ![Equiv.swap 0 1, Equiv.swap 1 2] (FreeGroup.of 0)) *
      (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3))⁻¹ =
      FreeGroup.lift ![Equiv.swap 0 1, Equiv.swap 1 2] (FreeGroup.of 0) at ha
  simp only [FreeGroup.lift_apply_of, Matrix.cons_val_zero] at ha
  revert ha
  decide

/-- The printed instance elaborates: `Ch_{GL_n}(S)` of a path-connected pointed space, through
`characterQuotientStackOfSpace` (`Γ = π₁(S, p)` in the `Concat` order); path-connectedness is the
regime in which `π₁(S, p)` sees all of `S`.
See more: Brochier, Jordan, Snyder, On dualizability of braided tensor categories, §1.5.2,
unnumbered, pdf p. 15.
Catalogue: qt-def-g-character-stack-ch-g-x. -/
noncomputable def printedInstance {k : CommRingCat.{0}} (S : Type) [TopologicalSpace S]
    [PathConnectedSpace S] (p : S) (n : ℕ) :
    Pseudofunctor (LocallyDiscrete (CommAlgCat.{0} k)) Cat.{1, 1} :=
  characterQuotientStackOfSpace (generalLinear n) S p

/-- `ℤ ≃+ 2πℤ`, `n ↦ n • 2π`, the deck group of `exp : ℝ → S¹` counted by winding number.
See more: Brochier, Jordan, Snyder, On dualizability of braided tensor categories, §1.5.2,
unnumbered, pdf p. 15.
Catalogue: qt-def-g-character-stack-ch-g-x. -/
noncomputable def zEquivDeck : ℤ ≃+ AddSubgroup.zmultiples (2 * Real.pi) :=
  (AddMonoidHom.ofInjective (f := zmultiplesHom ℝ (2 * Real.pi)) (by
    intro m n h
    simp only [zmultiplesHom_apply] at h
    have h2 : (2 * Real.pi) ≠ 0 := by positivity
    have : (m : ℝ) = n := (mul_left_inj' h2).1 (by simpa [zsmul_eq_mul] using h)
    exact_mod_cast this)).trans
    (AddEquiv.addSubgroupCongr (AddSubgroup.range_zmultiplesHom (2 * Real.pi)))

/-- The winding number `π₁(S¹, 1) → ℤ` (written multiplicatively), in the `Concat` order, from
the library's identification of `π₁(S¹, 1)` with the deck group of `exp : ℝ → S¹`.
See more: Brochier, Jordan, Snyder, On dualizability of braided tensor categories, §1.5.2,
unnumbered, pdf p. 15.
Catalogue: qt-def-g-character-stack-ch-g-x. -/
noncomputable def winding : FundamentalGroup.Concat Circle 1 →* Zm :=
  (AddEquiv.toMultiplicative zEquivDeck.symm).toMonoidHom.comp
    ((MulEquiv.opOp _).symm.toMonoidHom.comp
      (MulEquiv.op Circle.fundamentalGroupEquivZMultiples).toMonoidHom)

/-- The loop winding once around `S¹` has winding number `1`.
See more: Brochier, Jordan, Snyder, On dualizability of braided tensor categories, §1.5.2,
unnumbered, pdf p. 15.
Catalogue: qt-def-g-character-stack-ch-g-x. -/
theorem winding_generator :
    winding Circle.fundamentalGroupGenerator = Multiplicative.ofAdd 1 := by
  have h : zEquivDeck.symm ⟨2 * Real.pi, AddSubgroup.mem_zmultiples _⟩ = 1 := by
    rw [AddEquiv.symm_apply_eq]
    refine Subtype.ext ?_
    show 2 * Real.pi = zmultiplesHom ℝ (2 * Real.pi) 1
    simp
  simp [winding, Circle.fundamentalGroupGenerator, h]

/-- The representation `π₁(S¹, 1) → S₃` sending the loop once around to `(0 1)`.
See more: Brochier, Jordan, Snyder, On dualizability of braided tensor categories, §1.5.2,
unnumbered, pdf p. 15.
Catalogue: qt-def-g-character-stack-ch-g-x. -/
noncomputable def rhoC : (representations (FundamentalGroup.Concat Circle 1) S3).obj AQ :=
  show FundamentalGroup.Concat Circle 1 →* Equiv.Perm (Fin 3) from
    (show Zm →* Equiv.Perm (Fin 3) from rho).comp winding

/-- The trivial representation `π₁(S¹, 1) → S₃`.
See more: Brochier, Jordan, Snyder, On dualizability of braided tensor categories, §1.5.2,
unnumbered, pdf p. 15.
Catalogue: qt-def-g-character-stack-ch-g-x. -/
noncomputable def trivC : (representations (FundamentalGroup.Concat Circle 1) S3).obj AQ :=
  show FundamentalGroup.Concat Circle 1 →* Equiv.Perm (Fin 3) from 1

/-- `rhoC` takes the loop once around to `(0 1)`.
See more: Brochier, Jordan, Snyder, On dualizability of braided tensor categories, §1.5.2,
unnumbered, pdf p. 15.
Catalogue: qt-def-g-character-stack-ch-g-x. -/
theorem rhoC_generator :
    (show FundamentalGroup.Concat Circle 1 →* Equiv.Perm (Fin 3) from rhoC)
      Circle.fundamentalGroupGenerator = Equiv.swap 0 1 := by
  show (zpowersHom (Equiv.Perm (Fin 3)) (Equiv.swap 0 1))
    (winding Circle.fundamentalGroupGenerator) = Equiv.swap 0 1
  rw [winding_generator, zpowersHom_apply, toAdd_ofAdd, zpow_one]

/-- At the circle, `Γ = π₁(S¹, 1)`: in the quotient prestack at `ℚ` the points of the trivial
representation and of `rhoC` have no morphism between them. A reading that forgets `π₁` (the
trivial group in place of `π₁(S¹, 1)`, i.e. `BG`) has one point up to isomorphism and fails here.
See more: Brochier, Jordan, Snyder, On dualizability of braided tensor categories, §1.5.2,
unnumbered, pdf p. 15.
Catalogue: qt-def-g-character-stack-ch-g-x. -/
theorem circle_isEmpty_hom_triv_rhoC : IsEmpty (ofRep trivC ⟶ ofRep rhoC) := by
  refine ⟨fun f => ?_⟩
  obtain ⟨h, hh⟩ := exists_smul_eq_of_hom (ρ := trivC) (σ := rhoC) f
  have h2 : rhoC = h⁻¹ • trivC := by
    rw [← hh, inv_smul_smul]
  have h3 := congrArg
    (fun r : FundamentalGroup.Concat Circle 1 →* Equiv.Perm (Fin 3) =>
      r Circle.fundamentalGroupGenerator) h2
  change (show FundamentalGroup.Concat Circle 1 →* Equiv.Perm (Fin 3) from rhoC)
      Circle.fundamentalGroupGenerator =
    (show Equiv.Perm (Fin 3) from h⁻¹) * 1 * (show Equiv.Perm (Fin 3) from h⁻¹)⁻¹ at h3
  rw [rhoC_generator, mul_one, mul_inv_cancel] at h3
  revert h3
  decide

/-- At the circle, `Γ = π₁(S¹, 1)`: the points of `rhoC` and of its conjugate `c · rhoC` are
isomorphic points of the quotient prestack at `ℚ`, although the two representations differ (at the
loop once around: `(1 2)` against `(0 1)`).
See more: Brochier, Jordan, Snyder, On dualizability of braided tensor categories, §1.5.2,
unnumbered, pdf p. 15.
Catalogue: qt-def-g-character-stack-ch-g-x. -/
theorem circle_conj_iso_ne :
    Nonempty (ofRep rhoC ≅ ofRep (cyc • rhoC)) ∧ cyc • rhoC ≠ rhoC := by
  refine ⟨⟨ofRepIso cyc rfl⟩, fun h => ?_⟩
  have h3 := congrArg
    (fun r : FundamentalGroup.Concat Circle 1 →* Equiv.Perm (Fin 3) =>
      r Circle.fundamentalGroupGenerator) h
  change (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) *
      (show FundamentalGroup.Concat Circle 1 →* Equiv.Perm (Fin 3) from rhoC)
        Circle.fundamentalGroupGenerator *
      (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3))⁻¹ =
    (show FundamentalGroup.Concat Circle 1 →* Equiv.Perm (Fin 3) from rhoC)
      Circle.fundamentalGroupGenerator at h3
  rw [rhoC_generator] at h3
  revert h3
  decide

/-- Base change along `f : A ⟶ B` is the pull-back of torsors `QuotientStack.pullback f`, on the
points that satisfy the sheaf clause (the pseudofunctor's own map; by definition).
See more: Brochier, Jordan, Snyder, On dualizability of braided tensor categories, §1.5.2,
unnumbered, pdf p. 15.
Catalogue: qt-def-g-character-stack-ch-g-x. -/
theorem map_eq_pullback {k : CommRingCat.{u}} (Γ : Type u) [Group Γ]
    (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) {A B : CommAlgCat.{u} k} (f : A ⟶ B) :
    ((characterQuotientStack Γ G).map f.toLoc).toFunctor ⋙ ObjectProperty.ι _ =
      ObjectProperty.ι _ ⋙ Prestack.QuotientStack.pullback (G := G) (X := representations Γ G) f :=
  rfl

/-- The constant presheaf of groups `S₃` over `ℚ`: the constant maps `Spec S → S₃`.
See more: Ben-Zvi, Brochier, Jordan, Integrating quantum groups over surfaces, §1.3.3, unnumbered,
pdf p. 10.
Catalogue: qt-def-g-character-stack-ch-g-x. -/
def constS3 : CommAlgCat.{0} kQ ⥤ GrpCat.{0} where
  obj S := GrpCat.of (Pi.constMonoidHom (PrimeSpectrum S) (Equiv.Perm (Fin 3))).range
  map f := GrpCat.ofHom
    { toFun φ := ⟨fun p => φ.1 (PrimeSpectrum.comap f.hom.toRingHom p), by
        obtain ⟨_, g, rfl⟩ := φ
        exact ⟨g, rfl⟩⟩
      map_one' := rfl
      map_mul' _ _ := rfl }
  map_id S := by
    ext φ
    rfl
  map_comp f g := by
    ext φ
    rfl

/-- The two points of `Spec (ℚ × ℚ)`.
See more: Ben-Zvi, Brochier, Jordan, Integrating quantum groups over surfaces, §1.3.3, unnumbered,
pdf p. 10.
Catalogue: qt-def-g-character-stack-ch-g-x. -/
def twoPoints (b : Bool) : CommAlgCat.of ℚ (ℚ × ℚ) ⟶ AQ :=
  CommAlgCat.ofHom (bif b then AlgHom.fst ℚ ℚ ℚ else AlgHom.snd ℚ ℚ ℚ)

/-- The two points of `Spec (ℚ × ℚ)` are an fpqc cover of it.
See more: Ben-Zvi, Brochier, Jordan, Integrating quantum groups over surfaces, §1.3.3, unnumbered,
pdf p. 10.
Catalogue: qt-def-g-character-stack-ch-g-x. -/
theorem ofArrows_twoPoints_mem :
    Presieve.ofArrows (fun _ : Bool => op AQ) (fun b => (twoPoints b).op) ∈
      (CommAlgCat.fpqcPrecoverage kQ).coverings (op (CommAlgCat.of ℚ (ℚ × ℚ))) := by
  refine ⟨?_, 2, fun _ => op AQ, fun i => (twoPoints (i = 0)).op, fun i => ⟨_⟩, fun p => ?_⟩
  · rintro Y g ⟨b⟩
    cases b
    · let _ := (RingHom.snd ℚ ℚ).toAlgebra
      have : IsLocalization.Away ((0, 1) : ℚ × ℚ) ℚ := IsLocalization.away_snd
      have h : Module.Flat (ℚ × ℚ) ℚ := IsLocalization.flat ℚ (.powers ((0, 1) : ℚ × ℚ))
      exact h
    · let _ := (RingHom.fst ℚ ℚ).toAlgebra
      have : IsLocalization.Away ((1, 0) : ℚ × ℚ) ℚ := IsLocalization.away_fst
      have h : Module.Flat (ℚ × ℚ) ℚ := IsLocalization.flat ℚ (.powers ((1, 0) : ℚ × ℚ))
      exact h
  · obtain ⟨q | q, rfl⟩ := (PrimeSpectrum.primeSpectrumProd ℚ ℚ).symm.surjective p
    · refine ⟨0, q, PrimeSpectrum.ext (Ideal.ext fun a => ?_)⟩
      rw [PrimeSpectrum.primeSpectrumProd_symm_inl_asIdeal, Ideal.mem_prod]
      exact (and_iff_left Submodule.mem_top).symm
    · refine ⟨1, q, PrimeSpectrum.ext (Ideal.ext fun a => ?_)⟩
      rw [PrimeSpectrum.primeSpectrumProd_symm_inr_asIdeal, Ideal.mem_prod]
      exact (and_iff_right Submodule.mem_top).symm

/-- `IsFpqcSheafOver` shuts out the trivial torsor of the constant presheaf `S₃` over `Spec ℚ`: over
the two points of `Spec (ℚ × ℚ)` the permutations `1` and `(0 1)` are a compatible family, and no
constant map on `Spec (ℚ × ℚ)` takes both values. A reading without the sheaf clause (the quotient
prestack) keeps it.
See more: Ben-Zvi, Brochier, Jordan, Integrating quantum groups over surfaces, §1.3.3, unnumbered,
pdf p. 10.
Catalogue: qt-def-g-character-stack-ch-g-x. -/
theorem not_isFpqcSheafOver_constS3 :
    ¬ IsFpqcSheafOver (trivialTorsorProj constS3 (coyoneda.obj (op AQ))) := by
  classical
  intro h
  let s : AQ ⟶ CommAlgCat.of ℚ (ℚ × ℚ) := CommAlgCat.ofHom (Algebra.ofId ℚ (ℚ × ℚ))
  let φ : PrimeSpectrum (ℚ × ℚ) → Equiv.Perm (Fin 3) := fun p =>
    if ((1, 0) : ℚ × ℚ) ∈ p.asIdeal then 1 else Equiv.swap 0 1
  let o : PrimeSpectrum ℚ := ⟨⊥, Ideal.isPrime_bot⟩
  let x : Presieve.FamilyOfElements
      (unopUnop _ ⋙ trivialTorsor constS3 (coyoneda.obj (op AQ)))
      (Presieve.ofArrows (fun _ : Bool => op AQ) (fun b => (twoPoints b).op)) := fun Y g hg =>
    (⟨fun p => φ (PrimeSpectrum.comap g.unop.hom.toRingHom p), by
      obtain ⟨b⟩ := hg
      refine ⟨φ (PrimeSpectrum.comap (twoPoints b).hom.toRingHom o),
        funext fun p : PrimeSpectrum ℚ => ?_⟩
      rw [show p = o from PrimeSpectrum.ext (Ideal.eq_bot_of_prime _)]
      rfl⟩, s ≫ g.unop)
  obtain ⟨t, ⟨-, ht⟩, -⟩ := h _ s _ ofArrows_twoPoints_mem x
    (fun Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ hg => by
      refine Prod.ext (Subtype.ext (funext fun p => ?_)) ?_
      · exact congrArg (fun g : Z ⟶ op (CommAlgCat.of ℚ (ℚ × ℚ)) =>
          φ (PrimeSpectrum.comap g.unop.hom.toRingHom p)) hg
      · exact congrArg (fun g : Z ⟶ op (CommAlgCat.of ℚ (ℚ × ℚ)) => s ≫ g.unop) hg)
    fun Y g hg => rfl
  obtain ⟨⟨_, c, rfl⟩, _⟩ := t
  have hc (b : Bool) : c = φ (PrimeSpectrum.comap (twoPoints b).hom.toRingHom o) :=
    congrArg (fun q : constS3.obj AQ × (AQ ⟶ AQ) => q.1.1 o) (ht (twoPoints b).op ⟨b⟩)
  have h1 : c = Equiv.swap 0 1 := (hc true).trans (if_neg (one_ne_zero (α := ℚ)))
  have h2 : c = 1 := (hc false).trans (if_pos rfl)
  exact absurd (h1.symm.trans h2) (by decide)

/-- `characterQuotientStack` at `ℚ`, `Γ = ℤ`: no object of the character stack of `ℤ` for the
constant presheaf `S₃` has the point of a representation in the quotient prestack as its underlying
point (the sheaf clause shuts it out).
See more: Ben-Zvi, Brochier, Jordan, Integrating quantum groups over surfaces, §1.3.3, unnumbered,
pdf p. 10.
Catalogue: qt-def-g-character-stack-ch-g-x. -/
theorem ofRep_constS3_not_obj (ρ : (representations Zm constS3).obj AQ)
    (a : (characterQuotientStack Zm constS3).obj ⟨AQ⟩) : a.obj ≠ ofRep ρ := by
  intro h
  have ha := a.property
  rw [h] at ha
  exact not_isFpqcSheafOver_constS3 ha

/-- `characterQuotientStackOfSpace` at the circle: no object of the character stack of `S¹` for the
constant presheaf `S₃` has the point of a representation of `π₁(S¹, 1)` in the quotient prestack as
its underlying point.
See more: Brochier, Jordan, Snyder, On dualizability of braided tensor categories, §1.5.2,
unnumbered, pdf p. 15.
Catalogue: qt-def-g-character-stack-ch-g-x. -/
theorem circle_ofRep_constS3_not_obj
    (ρ : (representations (FundamentalGroup.Concat Circle 1) constS3).obj AQ)
    (a : (characterQuotientStackOfSpace constS3 Circle 1).obj ⟨AQ⟩) : a.obj ≠ ofRep ρ := by
  intro h
  have ha := a.property
  rw [h] at ha
  exact not_isFpqcSheafOver_constS3 ha

/-- `ℂ` as a `ℚ`-algebra.
See more: Ben-Zvi, Brochier, Jordan, Integrating quantum groups over surfaces, §1.3.3, unnumbered,
pdf p. 10.
Catalogue: qt-def-g-character-stack-ch-g-x. -/
noncomputable abbrev CQ : CommAlgCat.{0} kQ := CommAlgCat.of ℚ ℂ

/-- The trivial group functor over `ℚ`.
See more: Brochier, Jordan, Snyder, On dualizability of braided tensor categories, §1.5.2,
unnumbered, pdf p. 15.
Catalogue: qt-def-g-character-stack-ch-g-x. -/
abbrev G1 : CommAlgCat.{0} kQ ⥤ GrpCat.{0} := (Functor.const _).obj (GrpCat.of PUnit)

/-- The trivial group functor is an fpqc sheaf (`CommAlgCat.IsFpqcSheaf`): every family glues to
the one point.
See more: Brochier, Jordan, Snyder, On dualizability of braided tensor categories, §1.5.2,
unnumbered, pdf p. 15.
Catalogue: qt-def-g-character-stack-ch-g-x. -/
theorem isFpqcSheaf_G1 : CommAlgCat.IsFpqcSheaf (G1 ⋙ forget GrpCat) := by
  rw [CommAlgCat.IsFpqcSheaf, isSheaf_iff_isSheaf_of_type]
  intro X S hS x hx
  exact ⟨PUnit.unit, fun _ _ _ => rfl, fun _ _ => rfl⟩

/-- Degenerate: over the trivial group functor, the point of the trivial representation of
`π₁(S¹, 1)` is an object of `Ch_1(S¹)(ℚ)` (`isFpqcSheafOver_ofRep`), so the stack is not empty.
See more: Brochier, Jordan, Snyder, On dualizability of braided tensor categories, §1.5.2,
unnumbered, pdf p. 15.
Catalogue: qt-def-g-character-stack-ch-g-x. -/
theorem nonempty_obj_G1 : Nonempty ((characterQuotientStackOfSpace G1 Circle 1).obj ⟨AQ⟩) :=
  ⟨⟨ofRep (show FundamentalGroup.Concat Circle 1 →* PUnit from 1),
    isFpqcSheafOver_ofRep isFpqcSheaf_G1 _⟩⟩

/-- For an fpqc sheaf `G`, a morphism of `characterQuotientStack` between the points of `ρ` and
`σ` yields a conjugating element (`h · σ = ρ`): the stack's morphisms are the prestack's.
See more: Brochier, Jordan, Snyder, On dualizability of braided tensor categories, §1.5.2,
unnumbered, pdf p. 15.
Catalogue: qt-def-g-character-stack-ch-g-x. -/
theorem exists_smul_eq_of_stackHom {k : CommRingCat.{u}} {Γ : Type u} [Group Γ]
    {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} (hG : CommAlgCat.IsFpqcSheaf (G ⋙ forget GrpCat))
    {A : CommAlgCat.{u} k} {ρ σ : (representations Γ G).obj A}
    (f : (show (characterQuotientStack Γ G).obj ⟨A⟩ from ⟨ofRep ρ, isFpqcSheafOver_ofRep hG ρ⟩) ⟶
      (show (characterQuotientStack Γ G).obj ⟨A⟩ from ⟨ofRep σ, isFpqcSheafOver_ofRep hG σ⟩)) :
    ∃ h : G.obj A, h • σ = ρ :=
  exists_smul_eq_of_hom f.hom

/-- The additive group `𝔾_a` over `ℚ` (`A ↦ Multiplicative A`); `𝔾_a(ℚ) = ℚ` is not trivial.
See more: Ben-Zvi, Brochier, Jordan, Integrating quantum groups over surfaces, §1.3.3, unnumbered,
pdf p. 10.
Catalogue: qt-def-g-character-stack-ch-g-x. -/
abbrev GaQ : CommAlgCat.{0} kQ ⥤ GrpCat.{0} := AdditiveGroupFunctor.Ga kQ

/-- The representation `ρ : ℤ → 𝔾_a(ℚ)` sending the generator to `1 ∈ ℚ`.
See more: Ben-Zvi, Brochier, Jordan, Integrating quantum groups over surfaces, §1.3.3, unnumbered,
pdf p. 10.
Catalogue: qt-def-g-character-stack-ch-g-x. -/
def rhoGa : (representations Zm GaQ).obj AQ :=
  show Zm →* Multiplicative ℚ from zpowersHom (Multiplicative ℚ) (Multiplicative.ofAdd 1)

/-- The element `2 ∈ 𝔾_a(ℚ) = ℚ`.
See more: Ben-Zvi, Brochier, Jordan, Integrating quantum groups over surfaces, §1.3.3, unnumbered,
pdf p. 10.
Catalogue: qt-def-g-character-stack-ch-g-x. -/
def twoGa : GaQ.obj AQ := show Multiplicative ℚ from Multiplicative.ofAdd 2

/-- `𝔾_a` is commutative, so every `g ∈ 𝔾_a(ℚ)` fixes `rhoGa` under conjugation.
See more: Brochier, Jordan, Snyder, On dualizability of braided tensor categories, §1.5.2,
unnumbered, pdf p. 15.
Catalogue: qt-def-g-character-stack-ch-g-x. -/
theorem smul_rhoGa (g : GaQ.obj AQ) : g • rhoGa = rhoGa := by
  refine MonoidHom.ext fun γ => ?_
  let a : Multiplicative ℚ := g
  let b : Multiplicative ℚ := (show Zm →* Multiplicative ℚ from rhoGa) γ
  show a * b * a⁻¹ = b
  rw [mul_comm, inv_mul_cancel_left]

/-- `rhoGa` is not the trivial representation: it sends the generator to `1 ≠ 0` in `ℚ`.
See more: Ben-Zvi, Brochier, Jordan, Integrating quantum groups over surfaces, §1.3.3, unnumbered,
pdf p. 10.
Catalogue: qt-def-g-character-stack-ch-g-x. -/
theorem rhoGa_ne_one :
    (show Zm →* Multiplicative ℚ from rhoGa) ≠ (1 : Zm →* Multiplicative ℚ) := by
  intro h
  have h1 := congrArg (fun r : Zm →* Multiplicative ℚ =>
    Multiplicative.toAdd (r (Multiplicative.ofAdd 1))) h
  change Multiplicative.toAdd
    ((zpowersHom (Multiplicative ℚ) (Multiplicative.ofAdd 1)) (Multiplicative.ofAdd 1)) =
    Multiplicative.toAdd (1 : Multiplicative ℚ) at h1
  rw [zpowersHom_apply, toAdd_ofAdd, zpow_one, toAdd_ofAdd, toAdd_one] at h1
  exact one_ne_zero h1

/-- The automorphism of the point `ofRep rhoGa` (the trivial `𝔾_a`-torsor over `Spec ℚ` with the
map of `rhoGa`) given by `2 ∈ 𝔾_a(ℚ)` is not the identity: it moves the unit point `(0, id)` to
`(-2, id)` (both written additively). Over the trivial group functor every automorphism is
the identity; here the automorphisms of a point are not trivial.
See more: Ben-Zvi, Brochier, Jordan, Integrating quantum groups over surfaces, §1.3.3, unnumbered,
pdf p. 10.
Catalogue: qt-def-g-character-stack-ch-g-x. -/
theorem ofRepHom_twoGa_ne_id :
    (ofRepHom twoGa (smul_rhoGa twoGa) : ofRep rhoGa ⟶ ofRep rhoGa) ≠ 𝟙 (ofRep rhoGa) := by
  intro h
  have h1 := congrArg (fun f : ofRep rhoGa ⟶ ofRep rhoGa => Multiplicative.toAdd
    (show GaQ.obj AQ × (AQ ⟶ AQ) from f.hom.app AQ
      (show (ofRep rhoGa).tot.obj AQ from ((1 : GaQ.obj AQ), 𝟙 AQ))).1) h
  change Multiplicative.toAdd
    ((1 : Multiplicative ℚ) * (Multiplicative.ofAdd (2 : ℚ))⁻¹) =
    Multiplicative.toAdd (1 : Multiplicative ℚ) at h1
  rw [toAdd_mul, toAdd_inv, toAdd_one, toAdd_ofAdd, zero_add] at h1
  norm_num at h1

/-- `g ↦ ofRepHom g` is injective on `𝔾_a(ℚ)`: distinct elements give distinct automorphisms of
`ofRep rhoGa`, so its automorphisms contain a copy of `𝔾_a(ℚ) = ℚ`.
See more: Ben-Zvi, Brochier, Jordan, Integrating quantum groups over surfaces, §1.3.3, unnumbered,
pdf p. 10.
Catalogue: qt-def-g-character-stack-ch-g-x. -/
theorem ofRepHom_rhoGa_injective (g g' : GaQ.obj AQ)
    (h : (ofRepHom g (smul_rhoGa g) : ofRep rhoGa ⟶ ofRep rhoGa) = ofRepHom g' (smul_rhoGa g')) :
    g = g' := by
  have h1 := congrArg (fun f : ofRep rhoGa ⟶ ofRep rhoGa =>
    (show GaQ.obj AQ × (AQ ⟶ AQ) from f.hom.app AQ
      (show (ofRep rhoGa).tot.obj AQ from ((1 : GaQ.obj AQ), 𝟙 AQ))).1) h
  change (1 : GaQ.obj AQ) * ((GaQ.map (𝟙 AQ)).hom g)⁻¹ =
    (1 : GaQ.obj AQ) * ((GaQ.map (𝟙 AQ)).hom g')⁻¹ at h1
  rw [CategoryTheory.Functor.map_id, GrpCat.hom_id, MonoidHom.id_apply, MonoidHom.id_apply,
    one_mul, one_mul] at h1
  exact inv_injective h1

/-- Every automorphism of `ofRep rhoGa` in the quotient prestack at `ℚ` (whose morphisms are
those of `characterQuotientStack`) is `ofRepHom g` for some `g ∈ 𝔾_a(ℚ)`: with
`ofRepHom_rhoGa_injective`, the automorphisms of the point are `𝔾_a(ℚ) = ℚ`.
See more: Ben-Zvi, Brochier, Jordan, Integrating quantum groups over surfaces, §1.3.3, unnumbered,
pdf p. 10.
Catalogue: qt-def-g-character-stack-ch-g-x. -/
theorem exists_eq_ofRepHom_rhoGa (f : ofRep rhoGa ⟶ ofRep rhoGa) :
    ∃ g : GaQ.obj AQ, f = ofRepHom g (smul_rhoGa g) := by
  let e : (ofRep rhoGa).tot.obj AQ := ((1 : GaQ.obj AQ), 𝟙 AQ)
  obtain ⟨⟨a, y⟩, hq⟩ : ∃ q : GaQ.obj AQ × (AQ ⟶ AQ), f.hom.app AQ e = q := ⟨_, rfl⟩
  have hp : (ofRep rhoGa).proj.app AQ (f.hom.app AQ e) = (ofRep rhoGa).proj.app AQ e :=
    ConcreteCategory.congr_hom (NatTrans.congr_app f.hom_proj AQ) e
  rw [hq] at hp
  change y = 𝟙 AQ at hp
  subst hp
  refine ⟨a⁻¹, Prestack.QuotientStack.Hom.ext (NatTrans.ext (funext fun S => ?_))⟩
  ext ⟨h, x⟩
  have hn : f.hom.app S ((ofRep rhoGa).tot.map x e) =
      (ofRep rhoGa).tot.map x (f.hom.app AQ e) :=
    ConcreteCategory.congr_hom (f.hom.naturality x) e
  have hs := f.app_smul S h ((ofRep rhoGa).tot.map x e)
  rw [hn, hq] at hs
  have he : h • ((ofRep rhoGa).tot.map x e) = (h, x) :=
    Prod.ext ((congrArg (h * ·) (map_one (GaQ.map x).hom)).trans (mul_one h))
      (Category.id_comp x)
  rw [he] at hs
  change f.hom.app S (h, x) = (h * ((GaQ.map x).hom a⁻¹)⁻¹, x)
  rw [hs]
  change (h * (GaQ.map x).hom a, 𝟙 AQ ≫ x) = (h * ((GaQ.map x).hom a⁻¹)⁻¹, x)
  rw [map_inv, inv_inv, Category.id_comp]

/-- The trivial representation `ℤ → G1(ℚ)`, the only one.
See more: Ben-Zvi, Brochier, Jordan, Integrating quantum groups over surfaces, §1.3.3, unnumbered,
pdf p. 10.
Catalogue: qt-def-g-character-stack-ch-g-x. -/
def trivG1 : (representations Zm G1).obj AQ := show Zm →* PUnit from 1

/-- The contrast: over the trivial group functor `G1` the point of the trivial representation of
`ℤ` at `ℚ` has one endomorphism only, so a test of automorphisms at `G1` sees nothing that
`ofRepHom_twoGa_ne_id` sees at `𝔾_a`.
See more: Ben-Zvi, Brochier, Jordan, Integrating quantum groups over surfaces, §1.3.3, unnumbered,
pdf p. 10.
Catalogue: qt-def-g-character-stack-ch-g-x. -/
theorem hom_G1_eq (f f' : ofRep trivG1 ⟶ ofRep trivG1) : f = f' := by
  refine Prestack.QuotientStack.Hom.ext (NatTrans.ext (funext fun S => ?_))
  ext e
  have hp := ConcreteCategory.congr_hom (NatTrans.congr_app f.hom_proj S) e
  have hp' := ConcreteCategory.congr_hom (NatTrans.congr_app f'.hom_proj S) e
  exact Prod.ext (Subsingleton.elim (α := PUnit) _ _) (hp.trans hp'.symm)

/-- The uniqueness half of the sheaf clause at the example: `𝔾_a` over `ℚ` has at most one
amalgamation for every family over an fpqc covering presieve of any `Spec S` (through
`AdditiveGroupFunctor.isSeparatedFor_Ga`); the existence half is `isFpqcSheaf_GaQ` below, through
which `ofRep rhoGa` is the object `rhoGaPt` of `characterQuotientStack`.
See more: Ben-Zvi, Brochier, Jordan, Integrating quantum groups over surfaces, §1.3.3, unnumbered,
pdf p. 10.
Catalogue: qt-def-g-character-stack-ch-g-x. -/
theorem isSeparatedFor_GaQ {S : CommAlgCat.{0} kQ} {P : Presieve (op S)}
    (hP : P ∈ (CommAlgCat.fpqcPrecoverage kQ).coverings (op S)) :
    Presieve.IsSeparatedFor (unopUnop _ ⋙ GaQ ⋙ forget GrpCat) P :=
  AdditiveGroupFunctor.isSeparatedFor_Ga kQ hP

/-- Both halves of the sheaf condition at the example: `𝔾_a` over `ℚ` is an fpqc sheaf
(`CommAlgCat.IsFpqcSheaf`), by faithfully flat descent (`AdditiveGroupSheaf.isFpqcSheaf_Ga`).
See more: Ben-Zvi, Brochier, Jordan, Integrating quantum groups over surfaces, §1.3.3, unnumbered,
pdf p. 10.
Catalogue: qt-def-g-character-stack-ch-g-x. -/
theorem isFpqcSheaf_GaQ : CommAlgCat.IsFpqcSheaf (GaQ ⋙ forget GrpCat) :=
  AdditiveGroupSheaf.isFpqcSheaf_Ga kQ

/-- The point of the stack `Ch_{𝔾_a}(ℤ)` at `ℚ` given by `rhoGa`: the trivial `𝔾_a`-torsor over
`Spec ℚ` with the map of `rhoGa`, admitted by the sheaf clause `IsFpqcSheafOver` through
`isFpqcSheaf_GaQ`.
See more: Ben-Zvi, Brochier, Jordan, Integrating quantum groups over surfaces, §1.3.3, unnumbered,
pdf p. 10.
Catalogue: qt-def-g-character-stack-ch-g-x. -/
def rhoGaPt : (characterQuotientStack Zm GaQ).obj ⟨AQ⟩ :=
  ⟨ofRep rhoGa, isFpqcSheafOver_ofRep isFpqcSheaf_GaQ rhoGa⟩

/-- The stack `Ch_{𝔾_a}(ℤ)` has a point at `ℚ`, with `ρ` not trivial (`rhoGa_ne_one`).
See more: Ben-Zvi, Brochier, Jordan, Integrating quantum groups over surfaces, §1.3.3, unnumbered,
pdf p. 10.
Catalogue: qt-def-g-character-stack-ch-g-x. -/
theorem nonempty_obj_GaQ : Nonempty ((characterQuotientStack Zm GaQ).obj ⟨AQ⟩) :=
  ⟨rhoGaPt⟩

/-- The automorphism of the stack point `rhoGaPt` given by `2 ∈ 𝔾_a(ℚ)` (`ofRepIso`, which
`2 · rhoGa = rhoGa` allows since `𝔾_a` is commutative).
See more: Ben-Zvi, Brochier, Jordan, Integrating quantum groups over surfaces, §1.3.3, unnumbered,
pdf p. 10.
Catalogue: qt-def-g-character-stack-ch-g-x. -/
def autTwoGa : rhoGaPt ≅ rhoGaPt :=
  ObjectProperty.isoMk _ (ofRepIso twoGa (smul_rhoGa twoGa))

/-- In the stack itself, the automorphism `autTwoGa` of the point `rhoGaPt` is not the identity:
it moves the unit point `(0, id)` of the torsor to `(-2, id)` (both written additively). This is
the restatement of `ofRepHom_twoGa_ne_id` at the object of `characterQuotientStack`.
See more: Ben-Zvi, Brochier, Jordan, Integrating quantum groups over surfaces, §1.3.3, unnumbered,
pdf p. 10.
Catalogue: qt-def-g-character-stack-ch-g-x. -/
theorem autTwoGa_hom_ne_id : autTwoGa.hom ≠ 𝟙 rhoGaPt := by
  intro h
  exact ofRepHom_twoGa_ne_id (congrArg (fun f : rhoGaPt ⟶ rhoGaPt => f.hom) h)

/-- The automorphism `autTwoGa` is not of order two: its square moves the unit point `(0, id)` to
`(-4, id)` (written additively), so it is not the identity either. A reading in which the
automorphisms of a point are only sign changes (a group of exponent two) fails here.
See more: Ben-Zvi, Brochier, Jordan, Integrating quantum groups over surfaces, §1.3.3, unnumbered,
pdf p. 10.
Catalogue: qt-def-g-character-stack-ch-g-x. -/
theorem autTwoGa_hom_comp_ne_id : autTwoGa.hom ≫ autTwoGa.hom ≠ 𝟙 rhoGaPt := by
  intro h
  have h1 := congrArg (fun f : rhoGaPt ⟶ rhoGaPt => Multiplicative.toAdd
    (show GaQ.obj AQ × (AQ ⟶ AQ) from f.hom.hom.app AQ
      (show (ofRep rhoGa).tot.obj AQ from ((1 : GaQ.obj AQ), 𝟙 AQ))).1) h
  change Multiplicative.toAdd
    (((1 : Multiplicative ℚ) * (Multiplicative.ofAdd (2 : ℚ))⁻¹) *
      (Multiplicative.ofAdd (2 : ℚ))⁻¹) =
    Multiplicative.toAdd (1 : Multiplicative ℚ) at h1
  rw [toAdd_mul, toAdd_mul, toAdd_inv, toAdd_one, toAdd_ofAdd, zero_add] at h1
  norm_num at h1

/-- In the stack itself every automorphism of `rhoGaPt` is that of some `g ∈ 𝔾_a(ℚ)`, and
distinct `g` give distinct automorphisms (`exists_eq_ofRepHom_rhoGa`, `ofRepHom_rhoGa_injective`,
through the full inclusion into the prestack): the endomorphisms of the point are in bijection with
`𝔾_a(ℚ) = ℚ`.
See more: Ben-Zvi, Brochier, Jordan, Integrating quantum groups over surfaces, §1.3.3, unnumbered,
pdf p. 10.
Catalogue: qt-def-g-character-stack-ch-g-x. -/
theorem stackHom_rhoGa_bijective :
    (∀ f : rhoGaPt ⟶ rhoGaPt, ∃ g : GaQ.obj AQ, f.hom = ofRepHom g (smul_rhoGa g)) ∧
      ∀ g g' : GaQ.obj AQ,
        (ObjectProperty.homMk (ofRepHom g (smul_rhoGa g)) : rhoGaPt ⟶ rhoGaPt) =
          ObjectProperty.homMk (ofRepHom g' (smul_rhoGa g')) → g = g' :=
  ⟨fun f => exists_eq_ofRepHom_rhoGa f.hom, fun g g' h =>
    ofRepHom_rhoGa_injective g g' (congrArg (fun f : rhoGaPt ⟶ rhoGaPt => f.hom) h)⟩

/-- The arrow `Spec ℂ → Spec ℚ` (the algebra map `ℚ → ℂ`) in `(CommAlgCat ℚ)ᵒᵖ`.
See more: Ben-Zvi, Brochier, Jordan, Integrating quantum groups over surfaces, §1.3.3, unnumbered,
pdf p. 10.
Catalogue: qt-def-g-character-stack-ch-g-x. -/
noncomputable abbrev fCQ : op CQ ⟶ op AQ := (CommAlgCat.ofHom (Algebra.ofId ℚ ℂ)).op

/-- The point `(3, ℚ → ℂ)` of the total space of `ofRep rhoGa` over `ℂ` (`3 ∈ 𝔾_a(ℂ) = ℂ`).
See more: Ben-Zvi, Brochier, Jordan, Integrating quantum groups over surfaces, §1.3.3, unnumbered,
pdf p. 10.
Catalogue: qt-def-g-character-stack-ch-g-x. -/
noncomputable def threeC : (ofRep rhoGa).tot.obj CQ :=
  ((show Multiplicative ℂ from Multiplicative.ofAdd (3 : ℂ)), fCQ.unop)

/-- The sheaf clause of the stack point `rhoGaPt` at work over the fpqc cover
`{Spec ℂ → Spec ℚ}`: the one-member family `threeC` glues to exactly one point of the torsor over
the identity of `Spec ℚ`, and that point is `(3, id)`. Over the trivial group functor the fibre has
one point and the clause holds at once; here the fibre is `ℚ`, and the glued point is found by
descent (`isFpqcSheaf_GaQ`).
See more: Ben-Zvi, Brochier, Jordan, Integrating quantum groups over surfaces, §1.3.3, unnumbered,
pdf p. 10.
Catalogue: qt-def-g-character-stack-ch-g-x. -/
theorem rhoGaPt_glue_threeC :
    (∃! e : (ofRep rhoGa).tot.obj AQ, (ofRep rhoGa).proj.app AQ e = 𝟙 AQ ∧
      ((Presieve.FamilyOfElements.singletonEquiv (unopUnop _ ⋙ (ofRep rhoGa).tot) fCQ).symm
        threeC).IsAmalgamation e) ∧
    ((Presieve.FamilyOfElements.singletonEquiv (unopUnop _ ⋙ (ofRep rhoGa).tot) fCQ).symm
      threeC).IsAmalgamation
      (show (ofRep rhoGa).tot.obj AQ from
        ((show Multiplicative ℚ from Multiplicative.ofAdd (3 : ℚ)), 𝟙 AQ)) := by
  have hP : Presieve.singleton fCQ ∈ (CommAlgCat.fpqcPrecoverage kQ).coverings (op AQ) := by
    refine ⟨?_, 1, fun _ => op CQ, fun _ => fCQ, fun _ => Presieve.singleton_self fCQ, ?_⟩
    · rintro Y g ⟨⟩
      show (algebraMap ℚ ℂ).Flat
      exact RingHom.flat_algebraMap_iff.2 inferInstance
    · intro p
      refine ⟨0, ⟨⊥, Ideal.isPrime_bot⟩, PrimeSpectrum.ext ?_⟩
      exact (Ideal.eq_bot_of_prime _).trans (Ideal.eq_bot_of_prime _).symm
  refine ⟨rhoGaPt.property AQ (𝟙 AQ) _ hP _
    ((Presieve.FamilyOfElements.compatible_singleton_iff fCQ _).2 fun p₁ p₂ hp => by
      rw [Presieve.FamilyOfElements.singletonEquiv_symm_apply_self]
      refine Prod.ext ?_ (congrArg Quiver.Hom.unop hp)
      show Multiplicative.ofAdd (p₁.unop.hom (3 : ℂ)) = Multiplicative.ofAdd (p₂.unop.hom (3 : ℂ))
      exact congrArg Multiplicative.ofAdd
        ((map_ofNat p₁.unop.hom 3).trans (map_ofNat p₂.unop.hom 3).symm))
    (by
      rintro Y g ⟨⟩
      rw [Presieve.FamilyOfElements.singletonEquiv_symm_apply_self]
      exact (Category.id_comp _).symm), ?_⟩
  rintro Y g ⟨⟩
  rw [Presieve.FamilyOfElements.singletonEquiv_symm_apply_self]
  refine Prod.ext ?_ (show 𝟙 AQ ≫ fCQ.unop = fCQ.unop from Category.id_comp _)
  show Multiplicative.ofAdd (fCQ.unop.hom (3 : ℚ)) = Multiplicative.ofAdd (3 : ℂ)
  exact congrArg Multiplicative.ofAdd (map_ofNat fCQ.unop.hom 3)

/-- The unit point `(0, id)` of the torsor of `rhoGaPt` (written additively) does not glue the
family `threeC`: over the trivial group functor the one point of the fibre glues every family at
once, here the gluing `(3, id)` of `rhoGaPt_glue_threeC` differs from it.
See more: Ben-Zvi, Brochier, Jordan, Integrating quantum groups over surfaces, §1.3.3, unnumbered,
pdf p. 10.
Catalogue: qt-def-g-character-stack-ch-g-x. -/
theorem not_isAmalgamation_one_threeC :
    ¬ ((Presieve.FamilyOfElements.singletonEquiv (unopUnop _ ⋙ (ofRep rhoGa).tot) fCQ).symm
      threeC).IsAmalgamation
      (show (ofRep rhoGa).tot.obj AQ from ((1 : GaQ.obj AQ), 𝟙 AQ)) := by
  intro h
  have h1 := h fCQ (Presieve.singleton_self fCQ)
  rw [Presieve.FamilyOfElements.singletonEquiv_symm_apply_self] at h1
  have h2 := congrArg (fun p : (ofRep rhoGa).tot.obj CQ =>
    Multiplicative.toAdd (show Multiplicative ℂ from p.1)) h1
  change Multiplicative.toAdd ((GaQ.map fCQ.unop).hom (1 : GaQ.obj AQ)) = (3 : ℂ) at h2
  rw [map_one] at h2
  change Multiplicative.toAdd (1 : Multiplicative ℂ) = (3 : ℂ) at h2
  rw [toAdd_one] at h2
  norm_num at h2

end CharacterQuotientStackTests
