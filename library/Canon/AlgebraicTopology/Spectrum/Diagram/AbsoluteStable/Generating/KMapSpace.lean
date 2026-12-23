import Canon.AlgebraicTopology.Spectrum.Diagram.AbsoluteStable.Generating.KTensorHom

open CategoryTheory PointedTop KTop KTopStar MonoidalCategory Topology

noncomputable section

namespace WSpace

namespace FiniteCWSmall

/-- A based space with a finite CW structure injects into the fixed type `ℕ × (ℕ → ℝ)`: the map
`(Σ n, cell n) × (ℕ → ℝ) → X`, `((n, i), v) ↦ Φᵢ(v₀, …, vₙ₋₁)` through the characteristic maps, is
onto because the closed cells cover `X`, and the finitely many cells inject into `ℕ`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem exists_injective (A : FiniteCW.{0}) :
    ∃ f : A.obj → ℕ × (ℕ → ℝ), Function.Injective f := by
  obtain ⟨_, C, hC⟩ := A.property
  have hfin : Finite (Σ n, RelCWComplex.cell (Set.univ : Set A.obj) n) :=
    RelCWComplex.finite_cells_of_finite
  obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin (Σ n, RelCWComplex.cell (Set.univ : Set A.obj) n)
  let g : (Σ n, RelCWComplex.cell (Set.univ : Set A.obj) n) × (ℕ → ℝ) → A.obj :=
    fun p => RelCWComplex.map p.1.1 p.1.2 (fun k => p.2 k)
  have hg : Function.Surjective g := by
    intro x
    have hx : x ∈ (∅ ∪ ⋃ (n : ℕ) (j : RelCWComplex.cell (Set.univ : Set A.obj) n),
        RelCWComplex.map n j '' Metric.closedBall 0 1 : Set A.obj) := by
      rw [RelCWComplex.union']
      trivial
    simp only [Set.empty_union, Set.mem_iUnion, Set.mem_image] at hx
    obtain ⟨n, j, y, -, rfl⟩ := hx
    refine ⟨(⟨n, j⟩, fun k => if h : k < n then y ⟨k, h⟩ else 0), ?_⟩
    simp [g]
  refine ⟨fun x => ((e (Function.surjInv hg x).1 : ℕ), (Function.surjInv hg x).2), ?_⟩
  intro x x' h
  simp only [Prod.mk.injEq] at h
  apply Function.injective_surjInv hg
  exact Prod.ext (e.injective (Fin.ext h.1)) h.2

/-- A based space carried by a subset of `ℕ × (ℕ → ℝ)`: the subset, a topology on it, and a
basepoint. A `Type 0` of data.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (printed
p. 7).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def Carried : Type := Σ S : Set (ℕ × (ℕ → ℝ)), TopologicalSpace S × S

/-- The based space `(S, τ, s₀)` of a `Carried` datum.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (p. 7;
the category `W` of based finite CW complexes, whose objects are realised here concretely).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def Carried.toPointedTop (p : Carried) : PointedTop.{0} :=
  @PointedTop.mk p.1 p.2.1 p.2.2

/-- Every based finite CW complex is isomorphic, as a based space, to one carried by a subset of
`ℕ × (ℕ → ℝ)`: transport the topology and the basepoint along an injection (`exists_injective`).

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (p. 13;
the size bound on the based finite CW complexes used there).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem exists_carried_iso (A : FiniteCW.{0}) :
    ∃ p : Carried, Nonempty (A.obj ≅ p.toPointedTop) := by
  obtain ⟨f, hf⟩ := exists_injective A
  let e : A.obj ≃ Set.range f := Equiv.ofInjective f hf
  let t : TopologicalSpace (Set.range f) := TopologicalSpace.induced e.symm inferInstance
  refine ⟨⟨Set.range f, t, e A.obj.base⟩, ⟨?_⟩⟩
  have h1 : @Continuous _ _ _ t e :=
    continuous_induced_rng.2 (by simpa using continuous_id)
  have h2 : @Continuous _ _ t _ e.symm := continuous_induced_dom
  exact
    { hom := ⟨⟨e, h1⟩, rfl⟩
      inv := ⟨⟨e.symm, h2⟩, e.symm_apply_apply _⟩
      hom_inv_id := Subtype.ext (ContinuousMap.ext fun x => e.symm_apply_apply x)
      inv_hom_id := Subtype.ext (ContinuousMap.ext fun x => e.apply_symm_apply x) }

/-- The isomorphism class of `A ∈ W` as a set of `Type 0` data: the based spaces carried by
subsets of `ℕ × (ℕ → ℝ)` that are isomorphic to `A`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (p. 7;
the category `W` of based finite CW complexes).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def invariant (A : FiniteCW.{0}) : Set Carried :=
  {p | Nonempty (A.obj ≅ p.toPointedTop)}

/-- Objects of `W` with the same `invariant` are isomorphic.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (p. 7;
the category `W` of based finite CW complexes).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem iso_of_invariant_eq {A B : FiniteCW.{0}} (h : invariant A = invariant B) :
    Nonempty (A ≅ B) := by
  obtain ⟨p, ⟨i⟩⟩ := exists_carried_iso A
  have hp : p ∈ invariant B := by
    rw [← h]
    exact ⟨i⟩
  obtain ⟨j⟩ : Nonempty (B.obj ≅ p.toPointedTop) := hp
  exact ⟨ObjectProperty.isoMk _ (i ≪≫ j.symm)⟩

/-- The isomorphism classes of `W` form a small set: the skeleton of `W` injects into
`Set Carried` by `invariant`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (p. 13;
the smallness of the set of isomorphism classes of based finite CW complexes).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
instance smallSkeleton : Small.{0} (Skeleton FiniteCW.{0}) := by
  refine small_of_injective (f := fun s => invariant ((fromSkeleton FiniteCW.{0}).obj s)) ?_
  intro s t h
  obtain ⟨i⟩ := iso_of_invariant_eq h
  exact skeleton_skeletal (C := FiniteCW.{0}) (X := s) (Y := t)
    (Nonempty.intro (InducedCategory.isoMk i))

/-- `W` has a small skeleton: `FiniteCW.{0}` is essentially small (equivalent to a category whose
objects and maps form `Type 0`), since its skeleton is small and its hom-sets are in `Type 0`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (p. 13;
the use of a small skeleton of the category of based finite CW complexes).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
instance essentiallySmall : EssentiallySmall.{0} FiniteCW.{0} :=
  (essentiallySmall_iff _).2 ⟨inferInstance, inferInstance⟩

end FiniteCWSmall

namespace KWSpace

/-- The stand-in `skW` for the source's small skeleton of `W`: Mathlib's `SmallModel` of the
essentially small `FiniteCW.{0}`, a small category equivalent to `W` (`skInc`). It is not shown to
be skeletal (a skeleton in the strict sense); the constructions over it use only `skInc`, and
here "the small skeleton" names this small model.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (p. 7;
the small skeleton of `W` over which W-spaces are defined).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
abbrev SkW : Type := SmallModel.{0} FiniteCW.{0}

/-- The inclusion `skW → W`, an equivalence of categories (the inverse of `equivSmallModel`).

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (p. 7;
the inclusion of the small skeleton of `W`).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def skInc : SkW ⥤ FiniteCW.{0} := (equivSmallModel.{0} FiniteCW.{0}).inverse

/-- Maps `X → Y` of W-spaces in based k-spaces are the natural families over the small skeleton:
restriction along `skInc` is a bijection (whiskering by an equivalence is fully faithful).

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (printed
pp. 7–8), where maps of W-spaces are described through their components on a small skeleton.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def restrictEquiv (X Y : KWSpace) :
    (X ⟶ Y) ≃ (skInc ⋙ X.toFunctor ⟶ skInc ⋙ Y.toFunctor) :=
  (⟨fun f => f.hom, InducedCategory.homMk, fun _ => rfl, fun _ => rfl⟩ :
      (X ⟶ Y) ≃ (X.toFunctor ⟶ Y.toFunctor)).trans
    ((equivSmallModel.{0} FiniteCW.{0}).congrLeft
      (E := KTopStar.Obj.{0})).fullyFaithfulFunctor.homEquiv

/-- The points of `DT(X, Y)`: the families `f = (f_d)` of based maps `X(d) → Y(d)` over the
objects `d` of the small skeleton with `Y(α) ∘ f_d = f_e ∘ X(α)` for every `α : d → e` of `skW`
(the print's equalizer, as a set), packed as a natural transformation.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (printed
pp. 7–8), the equalizer describing the mapping space of W-spaces.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
structure DTSet (X Y : KWSpace) where
  /-- The natural family over the small skeleton. -/
  nat : skInc ⋙ X.toFunctor ⟶ skInc ⋙ Y.toFunctor

/-- The `d`-th coordinate of a point of `DT(X, Y)` in the product `∏_d F(X(d), Y(d))`: the based
map `f_d`, as a point of the based mapping space (the carrier of `F_*(X(d), Y(d))`).

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (printed
pp. 7–8): the product over the objects `d` of skD in the equalizer display.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def dtComp {X Y : KWSpace} (f : DTSet X Y) (d : SkW) :
    {v : Map (X.toFunctor.obj (skInc.obj d)).right (Y.toFunctor.obj (skInc.obj d)).right //
      fn v (KTopStar.base _) = KTopStar.base _} :=
  ⟨toM ⟨fun a => ap (f.nat.app d).right a,
    (f.nat.app d).right.hom.hom.continuous.continuousGeneratedBy⟩, ap_base (f.nat.app d)⟩

/-- The topology of the equalizer: the subspace topology of `∏_d F(X(d), Y(d))` (initial for the
coordinates `dtComp`).

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (printed
pp. 7–8), the equalizer defining the mapping space.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
instance dtTopology (X Y : KWSpace) : TopologicalSpace (DTSet X Y) :=
  TopologicalSpace.induced (fun f d => dtComp f d) inferInstance

/-- The basepoint of `DT(X, Y)`: the zero map `X → ∗ → Y`, levelwise constant at the basepoint.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (printed
p. 7).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def zeroMap (X Y : KWSpace) : DTSet X Y :=
  ⟨{ app := fun _ => bmk (fun _ => base _) continuous_const rfl
     naturality := fun _ _ _ => Under.UnderMorphism.ext (hom_ext' fun _ => (ap_base _).symm) }⟩

/-- The based space `DT(X, Y)` of maps of W-spaces in based k-spaces: the equalizer of `µ̃, ν̃`
over the small skeleton of `W`, as a subspace of the product, k-ified (the limit in k-spaces),
based at the zero map. Its points are the maps `X → Y` (`restrictEquiv`).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (printed
pp. 7–8), where the mapping space is defined as an equalizer over the small skeleton.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
abbrev DT (X Y : KWSpace) : KTopStar.Obj.{0} := ofPt (kify (DTSet X Y)) (toK (zeroMap X Y))

/-- The points of `DT(X, Y)` are the maps `X → Y`: a map goes to its natural family over the
small skeleton (`restrictEquiv`).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (printed
pp. 7–8).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def homEquivDTSet (X Y : KWSpace) : (X ⟶ Y) ≃ DTSet X Y :=
  (restrictEquiv X Y).trans ⟨DTSet.mk, DTSet.nat, fun _ => rfl, fun _ => rfl⟩

/-- `DT(X, Y)` embeds in the product: a point is fixed by its coordinates.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (printed
pp. 7–8).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem dtComp_injective (X Y : KWSpace) :
    Function.Injective fun (f : DTSet X Y) d => dtComp f d := by
  rintro ⟨f⟩ ⟨g⟩ h
  congr 1
  refine NatTrans.ext (funext fun d => Under.UnderMorphism.ext (hom_ext' fun x => ?_))
  exact congrArg (fun v => fn v.1 x) (congrFun h d)

/-- `DT(X, Y)` is the equalizer: a point `v = (v_d)` of `∏_d F(X(d), Y(d))` is a coordinate
family of `DT(X, Y)` iff `µ̃(v) = ν̃(v)`, i.e. `Y(α) ∘ v_d = v_e ∘ X(α)` for all `α : d → e` of
the small skeleton.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (printed
pp. 7–8), where `DT(X, Y)` is described as the equalizer of the two maps `µ̃, ν̃` out of the
product over the skeleton.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem mem_range_dtComp (X Y : KWSpace)
    (v : ∀ d : SkW, {w : Map (X.toFunctor.obj (skInc.obj d)).right
      (Y.toFunctor.obj (skInc.obj d)).right // fn w (KTopStar.base _) = KTopStar.base _}) :
    v ∈ Set.range (fun (f : DTSet X Y) d => dtComp f d) ↔
      ∀ {d d' : SkW} (α : d ⟶ d') (x : (X.toFunctor.obj (skInc.obj d)).right),
        ap (Y.toFunctor.map (skInc.map α)).right (fn (v d).1 x) =
          fn (v d').1 (ap (X.toFunctor.map (skInc.map α)).right x) := by
  constructor
  · rintro ⟨f, rfl⟩ d d' α x
    exact (congrArg (fun φ => ap φ.right x) (f.nat.naturality α)).symm
  · intro h
    let η : skInc ⋙ X.toFunctor ⟶ skInc ⋙ Y.toFunctor :=
      { app := fun d => bmk (fun x => fn (v d).1 x)
          ((IsGeneratedBy.continuous_iff (X := KTest.{0}) _).2 (fn (v d).1).prop) (v d).2
        naturality := fun _ _ α => Under.UnderMorphism.ext (hom_ext' fun x => (h α x).symm) }
    refine ⟨⟨η⟩, ?_⟩
    funext d
    exact Subtype.ext (map_ext fun _ => rfl)

/-- A based map `B → DT(X, Y)` on the small skeleton, on points: a family of based maps
`ψ_d : B → F_*(X(d), Y(d))` over the objects of `skW` on which `µ̃` and `ν̃` agree.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (printed
pp. 7–8), the equalizer description of `DT(X, Y)`.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
structure SkFamily (X Y : KWSpace) (B : KTopStar.Obj.{0}) where
  /-- The based map `B → F_*(X(d), Y(d))` at each object of the small skeleton. -/
  app : ∀ d : SkW, B ⟶ FStar (X.toFunctor.obj (skInc.obj d)) (Y.toFunctor.obj (skInc.obj d))
  /-- The two maps of the equalizer agree: `Y(α) ∘ ψ_d b = ψ_e b ∘ X(α)`. -/
  natural : ∀ {d d' : SkW} (g : d ⟶ d') (b : B.right) (x : (X.toFunctor.obj (skInc.obj d)).right),
    ap (Y.toFunctor.map (skInc.map g)).right (fn (fromK (ap (app d).right b)).1 x) =
      fn (fromK (ap (app d').right b)).1 (ap (X.toFunctor.map (skInc.map g)).right x)

/-- The pointed exponential law over the small skeleton: natural maps `X ∧ B → Y` over `skW`
correspond to families `SkFamily X Y B` (`η ↦ (b ↦ (x ↦ η_d [x, b]))`).

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, (1.2) (printed
p. 7), the adjunction between `X ∧ B` and `DT(X, -)`.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def skSmashEquiv (X Y : KWSpace) (B : KTopStar.Obj.{0}) :
    (skInc ⋙ (X.smash B).toFunctor ⟶ skInc ⋙ Y.toFunctor) ≃ SkFamily X Y B where
  toFun η :=
    { app := fun d => pHomEquiv pointedExpLaw _ _ _ (η.app d)
      natural := fun {_ _} g b x =>
        (congrArg (fun f => ap f.right (smk x b)) (η.naturality g)).symm }
  invFun P :=
    { app := fun d => (pHomEquiv pointedExpLaw _ _ _).symm (P.app d)
      naturality := fun _ _ g => Under.UnderMorphism.ext (hom_ext' (smash_ind fun x b =>
        (P.natural g b x).symm)) }
  left_inv η := NatTrans.ext (funext fun d => (pHomEquiv pointedExpLaw _ _ _).symm_apply_apply _)
  right_inv P := by
    cases P
    congr

/-- The point of `DT(X, Y)` at `b ∈ B` of a family `P`: the natural family `d ↦ P_d(b)`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, (1.2) (printed
p. 7).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def famAt {X Y : KWSpace} {B : KTopStar.Obj.{0}} (P : SkFamily X Y B) (b : B.right) :
    DTSet X Y :=
  ⟨{ app := fun d => bmk (fun x => fn (fromK (ap (P.app d).right b)).1 x)
      ((IsGeneratedBy.continuous_iff (X := KTest.{0}) _).2
        (fn (fromK (ap (P.app d).right b)).1).prop)
      (fromK (ap (P.app d).right b)).2
     naturality := fun _ _ g =>
      Under.UnderMorphism.ext (hom_ext' fun x => (P.natural g b x).symm) }⟩

/-- The coordinates of `famAt P b` are the points `P_d(b)`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, (1.2) (printed
p. 7).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem dtComp_famAt {X Y : KWSpace} {B : KTopStar.Obj.{0}} (P : SkFamily X Y B) (b : B.right)
    (d : SkW) : dtComp (famAt P b) d = fromK (ap (P.app d).right b) :=
  Subtype.ext (map_ext fun _ => rfl)

/-- `b ↦ famAt P b` is continuous into the equalizer: each coordinate is `P_d`, continuous.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, (1.2) (printed
p. 7).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem continuous_famAt {X Y : KWSpace} {B : KTopStar.Obj.{0}} (P : SkFamily X Y B) :
    Continuous (famAt P) := by
  refine continuous_induced_rng.2 (continuous_pi fun d => ?_)
  have hv := WithGeneratedByTopology.continuous_equiv (X := KTest.{0})
    (Y := {v : Map (X.toFunctor.obj (skInc.obj d)).right (Y.toFunctor.obj (skInc.obj d)).right //
      fn v (KTopStar.base _) = KTopStar.base _})
  exact (hv.comp (P.app d).right.hom.hom.continuous).congr fun b => (dtComp_famAt P b d).symm

/-- A based map `Ψ : B → DT(X, Y)` has continuous coordinates `b ↦ Ψ(b)_d`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, (1.2) (printed
p. 7).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem continuous_dtComp_comp {X Y : KWSpace} {B : KTopStar.Obj.{0}} (Ψ : B ⟶ DT X Y)
    (d : SkW) : Continuous fun b : B.right => dtComp (fromK (ap Ψ.right b)) d := by
  have hv := WithGeneratedByTopology.continuous_equiv (X := KTest.{0}) (Y := DTSet X Y)
  have h1 := hv.comp Ψ.right.hom.hom.continuous
  have h2 : Continuous fun f : DTSet X Y => dtComp f d :=
    (continuous_apply d).comp (continuous_induced_dom (f := fun f d => dtComp f d))
  exact h2.comp h1

/-- Based maps `B → DT(X, Y)` are the families over the small skeleton on which `µ̃` and `ν̃`
agree: the universal property of the equalizer of based k-spaces, on points.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (printed
pp. 7–8), the equalizer description of `DT(X, Y)`.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def skFamilyEquiv (X Y : KWSpace) (B : KTopStar.Obj.{0}) : SkFamily X Y B ≃ (B ⟶ DT X Y) where
  toFun P := bmk (fun b => toK (famAt P b))
    (continuous_toK_comp (A := B.right) (T := DTSet X Y) _ (continuous_famAt P))
    (congrArg toK (congrArg DTSet.mk (NatTrans.ext (funext fun d =>
      Under.UnderMorphism.ext (hom_ext' fun x => by
        show fn (fromK (ap (P.app d).right (base B))).1 x = _
        rw [ap_base]
        rfl)))))
  invFun Ψ :=
    { app := fun d => bmk (fun b => toK (dtComp (fromK (ap Ψ.right b)) d))
        (continuous_toK_comp (A := B.right) _ (continuous_dtComp_comp Ψ d))
        (by rw [ap_base]; rfl)
      natural := fun {_ _} g b x =>
        (congrArg (fun f => ap f.right x) ((fromK (ap Ψ.right b)).nat.naturality g)).symm }
  left_inv P := by
    cases P
    congr
  right_inv Ψ := Under.UnderMorphism.ext (hom_ext' fun b => by
    show toK _ = toK (fromK (ap Ψ.right b))
    exact congrArg toK (congrArg DTSet.mk (NatTrans.ext (funext fun d =>
      Under.UnderMorphism.ext (hom_ext' fun x => rfl)))))

/-- The isomorphism (1.2) with `DT(X, Y)` a based k-space: maps of W-spaces `X ∧ B → Y`
correspond to based maps `B → DT(X, Y)`; `η` goes to `b ↦ (x ↦ η [x, b])` (restrict to the small
skeleton, curry levelwise by the pointed exponential law, pack into the equalizer).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, (1.2) (p. 7).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def smashHomEquivDT (X Y : KWSpace) (B : KTopStar.Obj.{0}) :
    (X.smash B ⟶ Y) ≃ (B ⟶ DT X Y) :=
  (restrictEquiv (X.smash B) Y).trans ((skSmashEquiv X Y B).trans (skFamilyEquiv X Y B))

end KWSpace

end WSpace
