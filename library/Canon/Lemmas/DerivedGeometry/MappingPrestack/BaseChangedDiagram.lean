import Canon.Lemmas.DerivedGeometry.MappingPrestack.ConeLocality
import Canon.Lemmas.InfinityCat.InitialSectionAnodyne

/-!
# Base change of a diagram at a point

For a point `s` of `S` and a diagram `σ : K ⟶ S`, the triples of a vertex `a` of `K` and arrows
out of `s` and out of `σ a` with a common end project to `K`.  When over each vertex there is one
that is initial over this projection, a coproduct of `s` and `σ a`, these form a diagram, the base
change of `σ`, and restriction along a map of diagrams at the point `s` is restriction along the
map of the base changes.

## Main definitions and results

* `InfinityCat.LeftLocalization.pointTriples`, `pointTriples.base`: the triples and the
  projection.
* `InfinityCat.LeftLocalization.pointTriples.restricts_of_section`: the reduction to the base
  changed diagram.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite

noncomputable section

namespace InfinityCat.LeftLocalization

open mappingFibration

variable {S : SSet.{u}} {W K K' : Over S}

/-- The arrows out of `s` with their end at the end of an arrow out of a point of `K`. -/
abbrev pointTriples (s : S _⦋0⦌) (K : Over S) : SSet.{u} :=
  pullback (sliceEnd s) ((outgoingArrows S).obj K).hom

/-- Initiality over a map passes to the base change. -/
theorem isInitialOver_of_isPullback {P M C B : SSet.{u}} {a : P ⟶ M} {b : P ⟶ C} {f : M ⟶ B}
    {g : C ⟶ B} (sq : IsPullback a b f g) {v : P _⦋0⦌} (h : IsInitialOver f (a.app _ v)) :
    IsInitialOver b v := by
  intro n σ τ hστ hv
  obtain ⟨l, hl, hlf⟩ := h n (σ ≫ a) (τ ≫ g)
    (by rw [Category.assoc, sq.w, ← Category.assoc, hστ, Category.assoc]) (congrArg (a.app _) hv)
  exact ⟨sq.lift l τ hlf,
    sq.hom_ext (by rw [Category.assoc, sq.lift_fst, hl]) (by rw [Category.assoc, sq.lift_snd, hστ]),
    sq.lift_snd _ _ _⟩

namespace pointTriples

/-- The point of `K` of a triple. -/
abbrev base (s : S _⦋0⦌) (K : Over S) : pointTriples s K ⟶ K.left :=
  pullback.snd _ _ ≫ pullback.fst K.hom (arrowSource S)

/-- The common end of a triple. -/
abbrev hom (s : S _⦋0⦌) (K : Over S) : pointTriples s K ⟶ S :=
  pullback.snd _ _ ≫ ((outgoingArrows S).obj K).hom

/-- The map of triples induced by a map over `S`. -/
abbrev map (s : S _⦋0⦌) (g : K ⟶ K') : pointTriples s K ⟶ pointTriples s K' :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ ((outgoingArrows S).map g).left)
    (by rw [Category.assoc, Over.w ((outgoingArrows S).map g), pullback.condition])

/-- The triples over `K` are those over `K'` pulled back along `g`. -/
theorem isPullback_base (s : S _⦋0⦌) (g : K ⟶ K') :
    IsPullback (map s g) (base s K) (base s K') g.left := by
  have h₁ : IsPullback ((outgoingArrows S).map g).left (pullback.fst K.hom (arrowSource S))
      (pullback.fst K'.hom (arrowSource S)) g.left := by
    refine IsPullback.of_right ?_ (pullback.lift_fst _ _ _)
      (IsPullback.of_hasPullback K'.hom (arrowSource S)).flip
    change IsPullback (pullback.lift _ _ _ ≫ pullback.snd _ _) _ _ _
    rw [pullback.lift_snd, Over.w g]
    exact (IsPullback.of_hasPullback K.hom (arrowSource S)).flip
  refine IsPullback.paste_vert (IsPullback.of_bot ?_ (pullback.lift_snd _ _ _).symm
    (IsPullback.of_hasPullback (sliceEnd s) ((outgoingArrows S).obj K').hom).flip).flip h₁
  rw [pullback.lift_fst, Over.w ((outgoingArrows S).map g)]
  exact (IsPullback.of_hasPullback _ _).flip

/-- **Base change of a diagram at a point.** Let `τ'` be a section of the projection from the
triples over `K'` with values initial over it.  Restriction at `s` along a monomorphism `g` is a
trivial fibration as soon as restriction along `g` between the base changed diagrams is one. -/
theorem restricts_of_section [SSet.Quasicategory S] (s : S _⦋0⦌) (g : K ⟶ K') [Mono g.left]
    (hW : SSet.leftFibrations W.hom) (τ' : K'.left ⟶ pointTriples s K')
    (hτ' : τ' ≫ base s K' = 𝟙 _) (hinit : ∀ a, IsInitialOver (base s K') (τ'.app _ a))
    (h : Restricts (Over.homMk g.left rfl :
      Over.mk (g.left ≫ τ' ≫ hom s K') ⟶ Over.mk (τ' ≫ hom s K')) W) :
    Restricts ((arrowsOutMap ((outgoingArrows S).map g)).app
      (Over.mk (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S))) W := by
  have sq := isPullback_base s g
  let τ : K.left ⟶ pointTriples s K := sq.lift (g.left ≫ τ') (𝟙 _)
    (by rw [Category.assoc, hτ', Category.comp_id, Category.id_comp])
  have hτi : τ ≫ map s g = g.left ≫ τ' := sq.lift_fst _ _ _
  have hinit' : ∀ a, IsInitialOver (base s K) (τ.app _ a) := fun a ↦ by
    refine isInitialOver_of_isPullback sq ?_
    rw [← NatTrans.comp_app_apply, hτi, NatTrans.comp_app_apply]
    exact hinit _
  let i : Over.mk (hom s K) ⟶ Over.mk (hom s K') :=
    Over.homMk (map s g) (by
      change map s g ≫ pullback.snd _ _ ≫ _ = _
      rw [pullback.lift_snd_assoc, Category.assoc, Over.w ((outgoingArrows S).map g)]
      rfl)
  let jτ : Over.mk (g.left ≫ τ' ≫ hom s K') ⟶ Over.mk (hom s K) :=
    Over.homMk τ (by
      change τ ≫ hom s K = g.left ≫ τ' ≫ hom s K'
      rw [← reassoc_of% hτi]
      exact congrArg (τ ≫ ·) (Over.w i).symm)
  let jτ' : Over.mk (τ' ≫ hom s K') ⟶ Over.mk (hom s K') := Over.homMk τ' rfl
  have h₁ : Restricts jτ W :=
    restricts_of_leftAnodyne jτ (IsInitialOver.leftAnodyne_section (sq.lift_snd _ _ _) hinit') hW
  have h₂ : Restricts jτ' W := restricts_of_leftAnodyne jτ'
    (IsInitialOver.leftAnodyne_section hτ' hinit) hW
  let g' : Over.mk (g.left ≫ τ' ≫ hom s K') ⟶ Over.mk (τ' ≫ hom s K') := Over.homMk g.left rfl
  have e : g' ≫ jτ' = jτ ≫ i := Over.OverMorphism.ext hτi.symm
  have : Mono i.left := ⟨fun a b e ↦ sq.hom_ext e ((cancel_mono g.left).1 (by
    simp only [Category.assoc, ← sq.w]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ base s K') e).trans (Category.assoc _ _ _))))⟩
  have hi : Restricts i W := Restricts.of_comp_fst hW h₁ (e ▸ Restricts.comp (j := g') h h₂)
  exact Restricts.of_arrowIso (Arrow.isoMk (Over.isoMk (Iso.refl _) (Category.id_comp _))
    (Over.isoMk (Iso.refl _) (Category.id_comp _)) (by ext1; rfl)) hi

end pointTriples

end InfinityCat.LeftLocalization
