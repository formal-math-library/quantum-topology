import Canon.CategoryTheory.Enriched.FunctorCategory
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

universe w u u₁

open CategoryTheory MonoidalCategory Opposite

namespace CategoryTheory.EnrichedEndEqualizer

open Limits

section Braided

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
  {D : Type w} [EnrichedCategory V D] {M : Type u₁} [EnrichedCategory V M]
  (F G : EnrichedFunctor V D M) [HasEnrichedEnd F G]

/-- The legs `enrichedEnd.π F G` of the enriched end satisfy the wedge equation: the two maps
`∫_d M(Fd, Gd) ⊗ D(d, d') → M(Fd, Gd')`, through `F` and through `G`, agree (the braiding of
`V` moves `D(d, d')` to the left of the end for the first).
Original citation: Riehl, Categorical Homotopy Theory.
See more: Loregian, Coend calculus, arXiv:1501.02503v6, Proposition 4.3.4 proof, (4.60); Definition
4.3.9.
Catalogue: ht-def-enriched-end. -/
theorem enrichedEnd_π_wedge (d d' : D) :
    (β_ (enrichedEnd F G) (d ⟶[V] d')).hom ≫
        (F.map d d' ⊗ₘ enrichedEnd.π F G d') ≫ eComp V (F.obj d) (F.obj d') (G.obj d') =
      (enrichedEnd.π F G d ⊗ₘ G.map d d') ≫ eComp V (F.obj d) (G.obj d) (G.obj d') :=
  ((enrichedNatTransYoneda F G).reprx).naturality d d'

/-- The legs `enrichedEnd.π F G` of the enriched end are jointly monic.
Original citation: Riehl, Categorical Homotopy Theory.
See more: Loregian, Coend calculus, arXiv:1501.02503v6, Proposition 4.3.4 proof, (4.60); Definition
4.3.9.
Catalogue: ht-def-enriched-end. -/
theorem enrichedEnd_hom_ext {A : V} {f g : A ⟶ enrichedEnd F G}
    (h : ∀ d : D, f ≫ enrichedEnd.π F G d = g ≫ enrichedEnd.π F G d) : f = g := by
  apply (enrichedNatTransYoneda F G).representableBy.homEquiv.injective
  refine GradedNatTrans.ext (funext fun d => ?_)
  rw [(enrichedNatTransYoneda F G).representableBy.homEquiv_eq f,
    (enrichedNatTransYoneda F G).representableBy.homEquiv_eq g]
  exact h d

end Braided

section Symmetric

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [SymmetricCategory V]
  [MonoidalClosed V] {D : Type w} [EnrichedCategory V D] {M : Type u₁} [EnrichedCategory V M]
  (F G : EnrichedFunctor V D M)
  [HasProduct fun d : D => F.obj d ⟶[V] G.obj d]
  [HasProduct fun p : D × D => (ihom (p.1 ⟶[V] p.2)).obj (F.obj p.1 ⟶[V] G.obj p.2)]

/-- The source `∏_d M(Fd, Gd)` of the pair (7.3.3).
See more: Loregian, Coend calculus, arXiv:1501.02503v6, Proposition 4.3.4 proof, (4.60); Definition
4.3.9; Schwede, Global homotopy theory, arXiv:1802.09382; Riehl, Verity, Recognizing
quasi-categorical limits and colimits in homotopy coherent nerves, arXiv:1808.09834, (4.1.7).
Catalogue: ht-def-enriched-end. -/
noncomputable abbrev pairSrc : V :=
  ∏ᶜ fun d : D => F.obj d ⟶[V] G.obj d

/-- The target `∏_{d, d'} V(D(d, d'), M(Fd, Gd'))` of the pair (7.3.3).
Original citation: Riehl, Categorical Homotopy Theory.
See more: Loregian, Coend calculus, arXiv:1501.02503v6, Proposition 4.3.4 proof, (4.60); Definition
4.3.9.
Catalogue: ht-def-enriched-end. -/
noncomputable abbrev pairTgt : V :=
  ∏ᶜ fun p : D × D => (ihom (p.1 ⟶[V] p.2)).obj (F.obj p.1 ⟶[V] G.obj p.2)

/-- The `(d, d')`-component of the top arrow of (7.3.3), uncurried: project to `M(Fd, Gd)` and
compose in the second coordinate with `D(d, d')` (through `G` and the symmetry of `V`).
Original citation: Riehl, Categorical Homotopy Theory.
See more: Loregian, Coend calculus, arXiv:1501.02503v6, Proposition 4.3.4 proof, (4.60); Definition
4.3.9.
Catalogue: ht-def-enriched-end. -/
noncomputable def pairTopComp (p : D × D) :
    (p.1 ⟶[V] p.2) ⊗ pairSrc F G ⟶ (F.obj p.1 ⟶[V] G.obj p.2) :=
  (p.1 ⟶[V] p.2) ◁ Pi.π (fun d : D => F.obj d ⟶[V] G.obj d) p.1 ≫ (β_ _ _).hom ≫
    (F.obj p.1 ⟶[V] G.obj p.1) ◁ G.map p.1 p.2 ≫ eComp V (F.obj p.1) (G.obj p.1) (G.obj p.2)

/-- The `(d, d')`-component of the bottom arrow of (7.3.3), uncurried: project to
`M(Fd', Gd')` and precompose in the first coordinate with `D(d, d')` (through `F`).
Original citation: Riehl, Categorical Homotopy Theory.
See more: Loregian, Coend calculus, arXiv:1501.02503v6, Proposition 4.3.4 proof, (4.60); Definition
4.3.9.
Catalogue: ht-def-enriched-end. -/
noncomputable def pairBotComp (p : D × D) :
    (p.1 ⟶[V] p.2) ⊗ pairSrc F G ⟶ (F.obj p.1 ⟶[V] G.obj p.2) :=
  (p.1 ⟶[V] p.2) ◁ Pi.π (fun d : D => F.obj d ⟶[V] G.obj d) p.2 ≫
    F.map p.1 p.2 ▷ (F.obj p.2 ⟶[V] G.obj p.2) ≫ eComp V (F.obj p.1) (F.obj p.2) (G.obj p.2)

/-- The top arrow `∏_d M(Fd, Gd) → ∏_{d, d'} V(D(d, d'), M(Fd, Gd'))` of (7.3.3).
Original citation: Riehl, Categorical Homotopy Theory.
See more: Loregian, Coend calculus, arXiv:1501.02503v6, Proposition 4.3.4 proof, (4.60); Definition
4.3.9.
Catalogue: ht-def-enriched-end. -/
noncomputable def pairTop : pairSrc F G ⟶ pairTgt F G :=
  Pi.lift fun p => MonoidalClosed.curry (pairTopComp F G p)

/-- The bottom arrow `∏_d M(Fd, Gd) → ∏_{d, d'} V(D(d, d'), M(Fd, Gd'))` of (7.3.3).
Original citation: Riehl, Categorical Homotopy Theory.
See more: Loregian, Coend calculus, arXiv:1501.02503v6, Proposition 4.3.4 proof, (4.60); Definition
4.3.9.
Catalogue: ht-def-enriched-end. -/
noncomputable def pairBot : pairSrc F G ⟶ pairTgt F G :=
  Pi.lift fun p => MonoidalClosed.curry (pairBotComp F G p)

/-- A map `h : A → ∏_d M(Fd, Gd)` equalizes the pair (7.3.3) iff its components
`h ≫ Pi.π _ d` satisfy the wedge equation of Mathlib's `A`-graded `V`-natural transformations.
Original citation: Riehl, Categorical Homotopy Theory.
See more: Loregian, Coend calculus, arXiv:1501.02503v6, Proposition 4.3.4 proof, (4.60); Definition
4.3.9.
Catalogue: ht-def-enriched-end. -/
theorem comp_pairTop_eq_iff {A : V} (h : A ⟶ pairSrc F G) :
    h ≫ pairTop F G = h ≫ pairBot F G ↔ ∀ d d' : D,
      (β_ A (d ⟶[V] d')).hom ≫ (F.map d d' ⊗ₘ (h ≫ Pi.π _ d')) ≫
          eComp V (F.obj d) (F.obj d') (G.obj d') =
        ((h ≫ Pi.π _ d) ⊗ₘ G.map d d') ≫ eComp V (F.obj d) (G.obj d) (G.obj d') := by
  have top : ∀ d d' : D, (d ⟶[V] d') ◁ h ≫ pairTopComp F G (d, d') =
      (β_ A (d ⟶[V] d')).inv ≫ ((h ≫ Pi.π _ d) ⊗ₘ G.map d d') ≫
        eComp V (F.obj d) (G.obj d) (G.obj d') := by
    intro d d'
    dsimp only [pairTopComp]
    rw [← SymmetricCategory.braiding_swap_eq_inv_braiding, tensorHom_def, Category.assoc,
      ← whiskerLeft_comp_assoc, BraidedCategory.braiding_naturality_right_assoc]
  have bot : ∀ d d' : D, (d ⟶[V] d') ◁ h ≫ pairBotComp F G (d, d') =
      (F.map d d' ⊗ₘ (h ≫ Pi.π _ d')) ≫ eComp V (F.obj d) (F.obj d') (G.obj d') := by
    intro d d'
    dsimp only [pairBotComp]
    rw [tensorHom_def', Category.assoc, ← whiskerLeft_comp_assoc]
  constructor
  · intro hh d d'
    have hp := congrArg (fun k => k ≫ Pi.π _ (d, d')) hh
    simp only [Category.assoc, pairTop, pairBot, Pi.lift_π] at hp
    rw [← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_left] at hp
    have hq := MonoidalClosed.curry_injective hp
    rw [top, bot, Iso.inv_comp_eq] at hq
    exact hq.symm
  · intro hh
    refine Pi.hom_ext _ _ fun p => ?_
    simp only [Category.assoc, pairTop, pairBot, Pi.lift_π]
    rw [← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_left]
    congr 1
    rw [top p.1 p.2, bot p.1 p.2, Iso.inv_comp_eq]
    exact (hh p.1 p.2).symm

/-- Maps `A → ∏_d M(Fd, Gd)` equalizing the pair (7.3.3) are Mathlib's `A`-graded `V`-natural
transformations `F ⟶ G`, by taking components.
Original citation: Riehl, Categorical Homotopy Theory.
See more: Loregian, Coend calculus, arXiv:1501.02503v6, Proposition 4.3.4 proof, (4.60); Definition
4.3.9.
Catalogue: ht-def-enriched-end. -/
noncomputable def gradedEquiv (A : V) :
    {h : A ⟶ pairSrc F G // h ≫ pairTop F G = h ≫ pairBot F G} ≃
      GradedNatTrans ((Center.ofBraided V).obj A) F G where
  toFun h :=
    { app := fun d => h.1 ≫ Pi.π _ d
      naturality := (comp_pairTop_eq_iff F G h.1).1 h.2 }
  invFun σ := ⟨Pi.lift fun d => @id (A ⟶ (F.obj d ⟶[V] G.obj d)) (σ.app d), by
    rw [comp_pairTop_eq_iff]
    intro d d'
    rw [Pi.lift_π, Pi.lift_π]
    exact σ.naturality d d'⟩
  left_inv h := Subtype.ext (Pi.hom_ext _ _ fun d => Pi.lift_π _ _)
  right_inv σ := GradedNatTrans.ext (funext fun d => Pi.lift_π _ _)

/-- Components of `gradedEquiv`.
Original citation: Riehl, Categorical Homotopy Theory.
See more: Loregian, Coend calculus, arXiv:1501.02503v6, Proposition 4.3.4 proof, (4.60); Definition
4.3.9.
Catalogue: ht-def-enriched-end. -/
theorem gradedEquiv_app {A : V} (h : {h : A ⟶ pairSrc F G // h ≫ pairTop F G = h ≫ pairBot F G})
    (d : D) : (gradedEquiv F G A h).app d = h.1 ≫ Pi.π _ d :=
  rfl

/-- The legs of a fork on the pair (7.3.3), as an element of `enrichedNatTransYoneda F G` at
the fork's point.
Original citation: Riehl, Categorical Homotopy Theory.
See more: Loregian, Coend calculus, arXiv:1501.02503v6, Proposition 4.3.4 proof, (4.60); Definition
4.3.9.
Catalogue: ht-def-enriched-end. -/
noncomputable def forkLegs (c : Fork (pairTop F G) (pairBot F G)) :
    (enrichedNatTransYoneda F G).obj (op c.pt) :=
  gradedEquiv F G c.pt ⟨c.ι, c.condition⟩

/-- Acting on the legs of a fork by `l : A → c.pt` gives the `A`-graded transformation of
`l ≫ c.ι`.
Original citation: Riehl, Categorical Homotopy Theory.
See more: Loregian, Coend calculus, arXiv:1501.02503v6, Proposition 4.3.4 proof, (4.60); Definition
4.3.9.
Catalogue: ht-def-enriched-end. -/
theorem map_forkLegs (c : Fork (pairTop F G) (pairBot F G)) {A : V} (l : A ⟶ c.pt) :
    (enrichedNatTransYoneda F G).map l.op (forkLegs F G c) =
      gradedEquiv F G A ⟨l ≫ c.ι, by rw [Category.assoc, c.condition, Category.assoc]⟩ := by
  refine GradedNatTrans.ext (funext fun d => ?_)
  exact (Category.assoc _ _ _).symm

/-- A fork on the pair (7.3.3) is a limit iff, for every `A`, acting on its legs is a bijection
from `A ⟶ c.pt` to the `A`-graded `V`-natural transformations `F ⟶ G`.
Original citation: Riehl, Categorical Homotopy Theory.
See more: Loregian, Coend calculus, arXiv:1501.02503v6, Proposition 4.3.4 proof, (4.60); Definition
4.3.9.
Catalogue: ht-def-enriched-end. -/
theorem isLimit_iff_bijective (c : Fork (pairTop F G) (pairBot F G)) :
    Nonempty (IsLimit c) ↔ ∀ A : V, Function.Bijective
      fun l : A ⟶ c.pt => (enrichedNatTransYoneda F G).map l.op (forkLegs F G c) := by
  have key : ∀ A : V, Function.Bijective (fun l : A ⟶ c.pt =>
      (enrichedNatTransYoneda F G).map l.op (forkLegs F G c)) ↔
      Function.Bijective fun l : A ⟶ c.pt =>
        (⟨l ≫ c.ι, by rw [Category.assoc, c.condition, Category.assoc]⟩ :
          {h : A ⟶ pairSrc F G // h ≫ pairTop F G = h ≫ pairBot F G}) := by
    intro A
    have e : (fun l : A ⟶ c.pt => (enrichedNatTransYoneda F G).map l.op (forkLegs F G c)) =
        (gradedEquiv F G A) ∘ fun l : A ⟶ c.pt =>
          (⟨l ≫ c.ι, by rw [Category.assoc, c.condition, Category.assoc]⟩ :
            {h : A ⟶ pairSrc F G // h ≫ pairTop F G = h ≫ pairBot F G}) :=
      funext fun l => map_forkLegs F G c l
    rw [e]
    exact Equiv.comp_bijective _ _
  constructor
  · rintro ⟨hc⟩ A
    refine (key A).2 ⟨fun l₁ l₂ hl => Fork.IsLimit.hom_ext hc ?_, fun h => ?_⟩
    · have hv := congrArg Subtype.val hl
      exact hv
    · exact ⟨Fork.IsLimit.lift hc h.1 h.2, Subtype.ext (Fork.IsLimit.lift_ι' hc h.1 h.2)⟩
  · intro hb₀
    have hb := fun A => (key A).1 (hb₀ A)
    refine ⟨Fork.IsLimit.mk c
      (fun s => ((hb s.pt).2 ⟨s.ι, s.condition⟩).choose)
      (fun s => congrArg Subtype.val ((hb s.pt).2 ⟨s.ι, s.condition⟩).choose_spec)
      (fun s m hm => (hb s.pt).1 (Subtype.ext ?_))⟩
    exact hm.trans (congrArg Subtype.val ((hb s.pt).2 ⟨s.ι, s.condition⟩).choose_spec).symm

/-- A fork on the pair (7.3.3) is a limit iff its point represents
`enrichedNatTransYoneda F G` with the fork's legs as universal element.
Original citation: Riehl, Categorical Homotopy Theory.
See more: Loregian, Coend calculus, arXiv:1501.02503v6, Proposition 4.3.4 proof, (4.60); Definition
4.3.9.
Catalogue: ht-def-enriched-end. -/
theorem isLimit_iff_representableBy (c : Fork (pairTop F G) (pairBot F G)) :
    Nonempty (IsLimit c) ↔ ∃ R : (enrichedNatTransYoneda F G).RepresentableBy c.pt,
      R.homEquiv (𝟙 c.pt) = forkLegs F G c := by
  rw [isLimit_iff_bijective]
  constructor
  · intro hb
    refine ⟨{ homEquiv := Equiv.ofBijective _ (hb _), homEquiv_comp := fun f g => ?_ }, ?_⟩
    · simp only [Equiv.ofBijective_apply, op_comp, Functor.map_comp_apply]
    · simp only [Equiv.ofBijective_apply, op_id, Functor.map_id_apply]
  · rintro ⟨R, hR⟩ A
    have hfun : (fun l : A ⟶ c.pt => (enrichedNatTransYoneda F G).map l.op (forkLegs F G c)) =
        R.homEquiv := funext fun l => by rw [R.homEquiv_eq, hR]
    rw [hfun]
    exact R.homEquiv.bijective

/-- The fork on the pair (7.3.3) given by a representation of `enrichedNatTransYoneda F G`:
its legs are the components of the universal element.
Original citation: Riehl, Categorical Homotopy Theory.
See more: Loregian, Coend calculus, arXiv:1501.02503v6, Proposition 4.3.4 proof, (4.60); Definition
4.3.9.
Catalogue: ht-def-enriched-end. -/
noncomputable def forkOfRepresentableBy {X : V}
    (R : (enrichedNatTransYoneda F G).RepresentableBy X) : Fork (pairTop F G) (pairBot F G) :=
  Fork.ofι ((gradedEquiv F G X).symm (R.homEquiv (𝟙 X))).1
    ((gradedEquiv F G X).symm (R.homEquiv (𝟙 X))).2

/-- The legs of `forkOfRepresentableBy R` are the universal element of `R`.
Original citation: Riehl, Categorical Homotopy Theory.
See more: Loregian, Coend calculus, arXiv:1501.02503v6, Proposition 4.3.4 proof, (4.60); Definition
4.3.9.
Catalogue: ht-def-enriched-end. -/
theorem forkLegs_forkOfRepresentableBy {X : V}
    (R : (enrichedNatTransYoneda F G).RepresentableBy X) :
    forkLegs F G (forkOfRepresentableBy F G R) = R.homEquiv (𝟙 X) :=
  (gradedEquiv F G X).apply_symm_apply _

/-- An object `X` representing `enrichedNatTransYoneda F G`, with its legs, is an equalizer of
the pair (7.3.3).
Original citation: Riehl, Categorical Homotopy Theory.
See more: Loregian, Coend calculus, arXiv:1501.02503v6, Proposition 4.3.4 proof, (4.60); Definition
4.3.9.
Catalogue: ht-def-enriched-end. -/
noncomputable def isLimitForkOfRepresentableBy {X : V}
    (R : (enrichedNatTransYoneda F G).RepresentableBy X) :
    IsLimit (forkOfRepresentableBy F G R) :=
  ((isLimit_iff_representableBy F G _).2 ⟨R, (forkLegs_forkOfRepresentableBy F G R).symm⟩).some

/-- An object `X` represents `enrichedNatTransYoneda F G` iff it is the point of a limit fork on
the pair (7.3.3).
Original citation: Riehl, Categorical Homotopy Theory.
See more: Loregian, Coend calculus, arXiv:1501.02503v6, Proposition 4.3.4 proof, (4.60); Definition
4.3.9.
Catalogue: ht-def-enriched-end. -/
theorem nonempty_representableBy_iff (X : V) :
    Nonempty ((enrichedNatTransYoneda F G).RepresentableBy X) ↔
      ∃ c : Fork (pairTop F G) (pairBot F G), c.pt = X ∧ Nonempty (IsLimit c) := by
  constructor
  · rintro ⟨R⟩
    exact ⟨forkOfRepresentableBy F G R, rfl, ⟨isLimitForkOfRepresentableBy F G R⟩⟩
  · rintro ⟨c, rfl, hc⟩
    obtain ⟨R, -⟩ := (isLimit_iff_representableBy F G c).1 hc
    exact ⟨R⟩

/-- If the pair (7.3.3) has an equalizer, the enriched end exists.
Original citation: Riehl, Categorical Homotopy Theory.
See more: Loregian, Coend calculus, arXiv:1501.02503v6, Proposition 4.3.4 proof, (4.60); Definition
4.3.9.
Catalogue: ht-def-enriched-end. -/
theorem hasEnrichedEnd_of_hasEqualizer [HasEqualizer (pairTop F G) (pairBot F G)] :
    HasEnrichedEnd F G :=
  ⟨⟨_, (nonempty_representableBy_iff F G _).2
    ⟨_, rfl, ⟨limit.isLimit (parallelPair (pairTop F G) (pairBot F G))⟩⟩⟩⟩

variable [HasEnrichedEnd F G]

/-- The enriched end with its legs `enrichedEnd.π F G` as a fork on the pair (7.3.3).
Original citation: Riehl, Categorical Homotopy Theory.
See more: Loregian, Coend calculus, arXiv:1501.02503v6, Proposition 4.3.4 proof, (4.60); Definition
4.3.9.
Catalogue: ht-def-enriched-end. -/
noncomputable def enrichedEndFork : Fork (pairTop F G) (pairBot F G) :=
  forkOfRepresentableBy F G (enrichedNatTransYoneda F G).representableBy

/-- The fork map of `enrichedEndFork` is `Pi.lift (enrichedEnd.π F G)`.
Original citation: Riehl, Categorical Homotopy Theory.
See more: Loregian, Coend calculus, arXiv:1501.02503v6, Proposition 4.3.4 proof, (4.60); Definition
4.3.9.
Catalogue: ht-def-enriched-end. -/
theorem enrichedEndFork_ι : (enrichedEndFork F G).ι = Pi.lift (enrichedEnd.π F G) :=
  rfl

/-- The enriched end with its legs `enrichedEnd.π F G` is a limit fork of the pair (7.3.3).
Original citation: Riehl, Categorical Homotopy Theory.
See more: Loregian, Coend calculus, arXiv:1501.02503v6, Proposition 4.3.4 proof, (4.60); Definition
4.3.9.
Catalogue: ht-def-enriched-end. -/
noncomputable def isLimitEnrichedEndFork : IsLimit (enrichedEndFork F G) :=
  isLimitForkOfRepresentableBy F G _

variable [HasEqualizer (pairTop F G) (pairBot F G)]

/-- The enriched end is isomorphic to the equalizer of the pair (7.3.3).
Original citation: Riehl, Categorical Homotopy Theory.
See more: Loregian, Coend calculus, arXiv:1501.02503v6, Proposition 4.3.4 proof, (4.60); Definition
4.3.9.
Catalogue: ht-def-enriched-end. -/
noncomputable def enrichedEndIsoEqualizer :
    enrichedEnd F G ≅ equalizer (pairTop F G) (pairBot F G) :=
  IsLimit.conePointUniqueUpToIso (isLimitEnrichedEndFork F G)
    (limit.isLimit (parallelPair (pairTop F G) (pairBot F G)))

/-- The comparison `enrichedEndIsoEqualizer` commutes with the maps into `∏_d M(Fd, Gd)`.
Original citation: Riehl, Categorical Homotopy Theory.
See more: Loregian, Coend calculus, arXiv:1501.02503v6, Proposition 4.3.4 proof, (4.60); Definition
4.3.9.
Catalogue: ht-def-enriched-end. -/
theorem enrichedEndIsoEqualizer_hom_ι :
    (enrichedEndIsoEqualizer F G).hom ≫ equalizer.ι (pairTop F G) (pairBot F G) =
      Pi.lift (enrichedEnd.π F G) :=
  IsLimit.conePointUniqueUpToIso_hom_comp (isLimitEnrichedEndFork F G)
    (limit.isLimit (parallelPair (pairTop F G) (pairBot F G))) WalkingParallelPair.zero

/-- Under `enrichedEndIsoEqualizer`, the leg `enrichedEnd.π F G d` is the equalizer inclusion
followed by the product projection at `d`.
Original citation: Riehl, Categorical Homotopy Theory.
See more: Loregian, Coend calculus, arXiv:1501.02503v6, Proposition 4.3.4 proof, (4.60); Definition
4.3.9.
Catalogue: ht-def-enriched-end. -/
theorem enrichedEndIsoEqualizer_inv_π (d : D) :
    (enrichedEndIsoEqualizer F G).inv ≫ enrichedEnd.π F G d =
      equalizer.ι (pairTop F G) (pairBot F G) ≫ Pi.π _ d := by
  rw [Iso.inv_comp_eq, ← Category.assoc, enrichedEndIsoEqualizer_hom_ι, Pi.lift_π]

/-- The leg `enrichedEnd.π F G d` is the comparison with the equalizer of (7.3.3), then the
equalizer inclusion, then the product projection at `d`.
Original citation: Riehl, Categorical Homotopy Theory.
See more: Loregian, Coend calculus, arXiv:1501.02503v6, Proposition 4.3.4 proof, (4.60); Definition
4.3.9.
Catalogue: ht-def-enriched-end. -/
theorem enrichedEnd_π_eq (d : D) :
    enrichedEnd.π F G d = (enrichedEndIsoEqualizer F G).hom ≫
      equalizer.ι (pairTop F G) (pairBot F G) ≫ Pi.π _ d := by
  rw [← Category.assoc, enrichedEndIsoEqualizer_hom_ι, Pi.lift_π]

end Symmetric

end CategoryTheory.EnrichedEndEqualizer
