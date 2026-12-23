/-
Tests for open theories over changing sets of branes.
-/
import Canon.ChainFactorization.ChangeOfBranes
import Canon.ChainFactorization.TCFT.Sanity
import Canon.Lemmas.ChainFactorization.ClosedSector.OpenIntervals
import Canon.Lemmas.ChainFactorization.ConstantTheory
import Canon.Lemmas.ChainFactorization.ConstantTheory.Trace

/-!
# Tests for changing the set of branes

* a map of branes is applied to the ends of every interval and keeps the numbers of boundaries;
* the product of two intervals and an annulus beside a disc go to the surfaces with the new branes;
* the functor on open types is the restriction of that on open–closed types;
* maps of branes compose and the identity acts trivially, comparison maps included;
* restriction along a map of branes takes theories to theories, open and open–closed ones, and
  commutes with restriction to the open types; the homology of a restricted theory at several
  intervals is a tensor product;
* the morphisms over the identity are those of the theories with fixed branes;
* the constant theory has a morphism over every map of branes, and nothing maps to a theory
  without branes from one with a brane;
* with the trace `-1` the ground field is a theory with two branes in which surfaces act by signs;
  exchanging the branes is a morphism, and theories with different traces are not isomorphic;
* the cohomology of a circle is a theory with two branes, and `ℚ × ℚ` is none.
-/

noncomputable section

namespace ChainFactorization.ChangeOfBranesTests

universe u

open CategoryTheory DGSymmetricMonoidalCategory
open CellList (glueChain)

section Cells

variable (K : Type u) [Field K] [CharZero K] (d : ℤ) {M : Type}

/-- The disc that multiplies an interval from `a` to `b` with one from `b` to `c`. -/
abbrev product (a b c : M) :
    CellList (⟨0, 2, ![a, b], ![b, c]⟩ : OpenClosedBoundary M) ⟨0, 1, ![a], ![c]⟩ :=
  [.disc [(0, some b), (1, some c), (2, some a)], .openIn 0 0, .openIn 1 1, .openOut 0 2]

/-- The product is a surface. -/
theorem isNodal_product : (product (0 : Fin 3) 1 2).IsNodal := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by simp, by simp,
    by simp, ?_, ?_, by simp, ?_, by simp [CellList.closedInSlots, CellItem.closedInIndex]⟩
  · intro o a h
    have : o = 0 ∧ a = 0 ∨ o = 1 ∧ a = 1 := by simpa using h
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩
  · intro o a h
    obtain ⟨rfl, rfl⟩ : o = 0 ∧ a = 2 := by simpa using h
    exact ⟨rfl, rfl⟩
  · intro a ha h
    simp [CellList.slots, CellItem.word] at ha
    rcases ha with rfl | rfl | rfl <;> exact absurd h (by decide)

/-- The disc multiplying two intervals between the branes `0`, `1`, `2` goes to the one between
their images. -/
theorem map_product (f : Fin 3 → M) :
    (OpenClosed.mapBranes f).map (X := ⟨⟨0, 2, ![0, 1], ![1, 2]⟩⟩) (Y := ⟨⟨0, 1, ![0], ![2]⟩⟩)
        (chainClass K d (product 0 1 2)) =
      chainClass K d (α := mapBoundary f ⟨0, 2, ![0, 1], ![1, 2]⟩)
        (β := mapBoundary f ⟨0, 1, ![0], ![2]⟩) (product (f 0) (f 1) (f 2)) :=
  mapChains_chainClass f isNodal_product

/-- The same in the open category. -/
theorem open_map_product (f : Fin 3 → M) :
    (Open.mapBranes f).map (X := ⟨⟨⟨0, 2, ![0, 1], ![1, 2]⟩⟩, rfl⟩)
        (Y := ⟨⟨⟨0, 1, ![0], ![2]⟩⟩, rfl⟩)
        (ObjectProperty.homMk (chainClass K d (product 0 1 2))) =
      ObjectProperty.homMk (chainClass K d (α := mapBoundary f ⟨0, 2, ![0, 1], ![1, 2]⟩)
        (β := mapBoundary f ⟨0, 1, ![0], ![2]⟩) (product (f 0) (f 1) (f 2))) :=
  InducedCategory.hom_ext (map_product K d f)

/-- The annulus from an interval with both ends on `a` to a circle, and the disc whose boundary
is free on `b`. -/
abbrev annulusBesideDisc (a b : M) :
    CellList (⟨0, 1, ![a], ![a]⟩ : OpenClosedBoundary M) ⟨1, 0, ![], ![]⟩ :=
  [.annulus 0 [(0, some a)], .openIn 0 0, .freeDisc b]

/-- They are a surface. -/
theorem isNodal_annulusBesideDisc : (annulusBesideDisc false true).IsNodal := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by simp, by simp,
    by simp, ?_, by simp, by simp, ?_, by simp [CellList.closedInSlots, CellItem.closedInIndex]⟩
  · intro o a h
    obtain ⟨rfl, rfl⟩ : o = 0 ∧ a = 0 := by simpa using h
    exact ⟨rfl, rfl⟩
  · intro a ha h
    obtain rfl : a = 0 := by simpa [CellList.slots, CellItem.word] using ha
    exact absurd h (by decide)

/-- On a free boundary without intervals the brane changes as well; circles carry none. -/
theorem map_annulusBesideDisc (f : Bool → M) :
    (OpenClosed.mapBranes f).map (X := ⟨⟨0, 1, ![false], ![false]⟩⟩) (Y := ⟨⟨1, 0, ![], ![]⟩⟩)
        (chainClass K d (annulusBesideDisc false true)) =
      chainClass K d (α := mapBoundary f ⟨0, 1, ![false], ![false]⟩)
        (β := mapBoundary f ⟨1, 0, ![], ![]⟩) (annulusBesideDisc (f false) (f true)) :=
  mapChains_chainClass f isNodal_annulusBesideDisc

end Cells

variable (K : Type u) [Field K] [CharZero K] (d : ℤ) {L L' : Type u}

/-- The map is applied to both ends of every interval; the numbers stay. -/
theorem obj_boundary (f : L → L') (C O : ℕ) (s t : Fin O → L) :
    (OpenClosed.mapBranes (K := K) (d := d) f).obj ⟨⟨C, O, s, t⟩⟩ =
      ⟨⟨C, O, fun o => f (s o), fun o => f (t o)⟩⟩ := rfl

/-- On open types the functor is that of open–closed ones. -/
theorem mapBranes_openInclusion (f : L → L') {X Y : Open K d L} (x : X ⟶ Y) :
    (openInclusion K d L').obj ((Open.mapBranes f).obj X) =
        (OpenClosed.mapBranes f).obj ((openInclusion K d L).obj X) ∧
      ((Open.mapBranes f).map x).hom = (OpenClosed.mapBranes f).map x.hom :=
  ⟨rfl, rfl⟩

/-- Two maps of branes in succession act as their composite. -/
theorem mapBranes_comp {L'' : Type u} (f : L → L') (g : L' → L'') {X Y : Open K d L} (x : X ⟶ Y) :
    (Open.mapBranes g).map ((Open.mapBranes f).map x) = (Open.mapBranes (g ∘ f)).map x :=
  Open.mapBranes_map_map f g x

/-- The identity of branes acts as the identity, comparison maps included. -/
theorem mapBranes_id {X Y : Open K d L} (x : X ⟶ Y) :
    (Open.mapBranes (id : L → L)).map x = x ∧
      (Open.mapBranes (id : L → L)).μ X Y = 𝟙 (tensorObj (R := K) X Y) :=
  ⟨Open.mapBranes_id_map x, Open.mapBranes_id_μ X Y⟩

/-- Restriction along a map of branes gives a theory. -/
theorem exists_restricted_theory (f : L → L') (Ψ : OpenTCFT K d L') :
    ∃ Φ : OpenTCFT K d L, Φ.obj = (restrict (Open.mapBranes f)).obj Ψ.obj :=
  ⟨(restrictTheory (Open.mapBranes f) (Open.isHSplit_mapBranes f)).obj Ψ, rfl⟩

/-- Circles carry no branes, so `f_*` keeps the types without open boundaries. -/
theorem obj_closedCircles (f : L → L') (C : ℕ) :
    (OpenClosed.mapBranes f).obj (closedCircles K d L C) = closedCircles K d L' C :=
  congrArg OpenClosed.mk (congrArg₂ (OpenClosedBoundary.mk C 0) (Subsingleton.elim _ _)
    (Subsingleton.elim _ _))

/-- The comparison maps of `f_*` are isomorphisms on open–closed types too, so restriction takes
open–closed theories to open–closed theories. -/
theorem exists_restricted_openClosedTheory (f : L → L') (Ψ : OpenClosedTCFT K d L') :
    ∃ Φ : OpenClosedTCFT K d L,
      Φ.functor = (restrict (OpenClosed.mapBranes f)).obj Ψ.functor := by
  have hs : (OpenClosed.mapBranes (K := K) (d := d) f).IsHSplit := fun X Y => by
    let e := BoundaryIso.unionMapBranes f X.boundary Y.boundary
    let A : ChainDGCategory.ZeroCycleCategory (OpenClosed K d L') :=
      ⟨tensorObj (R := K) ((OpenClosed.mapBranes f).obj X) ((OpenClosed.mapBranes f).obj Y)⟩
    let B : ChainDGCategory.ZeroCycleCategory (OpenClosed K d L') :=
      ⟨(OpenClosed.mapBranes f).obj (tensorObj (R := K) X Y)⟩
    let φ : A ⟶ B := ⟨(OpenClosed.mapBranes f).μ X Y, (OpenClosed.mapBranes f).μ_mem X Y⟩
    let ψ : B ⟶ A := ⟨surfaceRelabel K d e.symm, surfaceRelabel_mem _,
      boundaryChain_surfaceRelabel _⟩
    have h₁ : glueChain K d _ _ _ (surfaceRelabel K d e) (surfaceRelabel K d e.symm) =
        surfaceId K d _ := by
      rw [glueChain_surfaceRelabel, BoundaryIso.self_trans_symm, surfaceRelabel_refl]
    have h₂ : glueChain K d _ _ _ (surfaceRelabel K d e.symm) (surfaceRelabel K d e) =
        surfaceId K d _ := by
      rw [glueChain_surfaceRelabel, BoundaryIso.symm_trans_self, surfaceRelabel_refl]
    have : IsIso φ := ⟨ψ, WideSubcategory.hom_ext _ h₁, WideSubcategory.hom_ext _ h₂⟩
    show IsIso ((CategoryTheory.Quotient.functor
      (ChainDGCategory.zeroBoundaryRel (OpenClosed K d L'))).map φ)
    infer_instance
  exact ⟨(restrictTheory (OpenClosed.mapBranes f) hs).obj Ψ, rfl⟩

/-- Let `i` be the inclusion of the open types. The restrictions `i^* f^* Ψ` and `f^* i^* Ψ` of an
open–closed theory have the same values, on which surfaces act in the same way. -/
theorem restrict_openInclusion_mapBranes (f : L → L') (Ψ : OpenClosedTCFT K d L')
    {X Y : Open K d L} (x : X ⟶ Y) :
    ((restrict (openInclusion K d L)).obj
        ((restrict (OpenClosed.mapBranes f)).obj Ψ.functor)).act x =
      ((restrict (Open.mapBranes f)).obj ((restrict (openInclusion K d L')).obj Ψ.functor)).act x :=
  rfl

/-- The homology of a restricted open theory `f^* Ψ` at several intervals is the tensor product of
the homologies of `Ψ` at the intervals between the images of the branes, if `Ψ` has the homology of
the ground field at the empty type. -/
theorem homology_restricted_intervals (f : L → L') (Ψ : OpenTCFT K d L')
    (h : HasUnitHomology Ψ.functor (emptyOpen K d L')) (α : List (L × L)) (n : ℤ) :
    Nonempty ((valueComplex Ψ.functor
        ((Open.mapBranes f).obj (TheoryCalabiYau.openObject α))).homology n ≅
      (α.foldr (fun p V => HomologicalComplex.tensorObj (homologyComplex (valueComplex Ψ.functor
          ((Open.mapBranes f).obj (TheoryCalabiYau.openObject [p])))) V)
        (HomologicalComplex.tensorUnit (ModuleCat.{u} K) (ComplexShape.down ℤ))).X n) := by
  let Φ : OpenTCFT K d L := (restrictTheory (Open.mapBranes f) (Open.isHSplit_mapBranes f)).obj Ψ
  have e : (Open.mapBranes f).obj (emptyOpen K d L) = emptyOpen K d L' :=
    ObjectProperty.FullSubcategory.ext (obj_closedCircles K d f 0)
  have hΦ : HasUnitHomology Φ.functor (emptyOpen K d L) := by
    have : HasUnitHomology Ψ.functor ((Open.mapBranes f).obj (emptyOpen K d L)) := e ▸ h
    exact this
  exact ClosedSector.nonempty_homology_openObject_iso hΦ α n

/-- The morphisms over the identity of branes are exactly those of theories with fixed branes. -/
theorem fibre_morphisms (Φ Ψ : OpenTCFT K d L) :
    (∀ φ : Φ ⟶ Ψ, ∃ g : (⟨L, Φ⟩ : OpenTCFTOverBranes K d) ⟶ ⟨L, Ψ⟩,
      g.map = id ∧ ∀ (X : Open K d L) (x : Φ.obj.obj X), HEq (g.hom.app X x) (φ.hom.app X x)) ∧
    ∀ g : (⟨L, Φ⟩ : OpenTCFTOverBranes K d) ⟶ ⟨L, Ψ⟩, g.map = id →
      ∃ φ : Φ ⟶ Ψ, ∀ (X : Open K d L) (x : Φ.obj.obj X), HEq (g.hom.app X x) (φ.hom.app X x) := by
  let u : Ψ.obj ⟶ (restrict (Open.mapBranes (id : L → L))).obj Ψ.obj :=
    (𝟙 (⟨L, Ψ⟩ : OpenTCFTOverBranes K d) : OpenTCFTOverBranes.Hom _ _).hom
  let v : (restrict (Open.mapBranes (id : L → L))).obj Ψ.obj ⟶ Ψ.obj :=
    { app := fun _ => LinearMap.id
      app_mem := fun h => h
      d_app := fun _ => rfl
      app_act := fun a x => (u.app_act a x).symm
      app_μ := fun x y => (u.app_μ x y).symm }
  refine ⟨fun φ => ⟨⟨id, φ.hom ≫ u⟩, rfl, fun X x => HEq.rfl⟩, ?_⟩
  rintro ⟨m, h⟩ (rfl : m = id)
  exact ⟨ObjectProperty.homMk (h ≫ v), fun X x => HEq.rfl⟩

theorem pointChainCount_mapChains (f : L → L') {α β : OpenClosedBoundary L}
    (x : SurfaceChains K 0 α β) :
    pointChainCount K _ _ (mapChains f K 0 x) = pointChainCount K α β x := by
  refine DFunLike.congr_fun (f := pointChainCount K _ _ ∘ₗ mapChains f K 0)
    (g := pointChainCount K α β) (surfaceChains_ext fun l hl => ?_) x
  rw [LinearMap.comp_apply, mapChains_chainClass f hl, pointChainCount_chainClass (hl.mapBranes f),
    pointChainCount_chainClass hl, pointWeight, pointWeight, CellList.degree_mapBranes]

/-- The constant theory maps to itself over every map of branes, identically on values. -/
theorem exists_hom_constantOpenTheory (f : L → L') :
    ∃ g : (⟨L, constantOpenTheory K L⟩ : OpenTCFTOverBranes K 0) ⟶
        ⟨L', constantOpenTheory K L'⟩,
      g.map = f ∧ ∀ (X : Open K 0 L) (x : K), g.hom.app X x = x := by
  refine ⟨⟨f,
    { app := fun _ => LinearMap.id
      app_mem := fun h => h
      d_app := fun _ => rfl
      app_act := fun {X Y} a x => by
        show pointChainCount K _ _ a.hom • x = pointChainCount K _ _ (mapChains f K 0 a.hom) • x
        rw [pointChainCount_mapChains]
      app_μ := fun {X Y} (x : K) (y : K) => by
        show x * y =
          pointChainCount K _ _ (surfaceRelabel K 0
            (BoundaryIso.unionMapBranes f X.obj.boundary Y.obj.boundary)) • (x * y)
        rw [relabel_count, one_smul] }⟩, rfl, fun _ _ => rfl⟩

/-- A disc between intervals as a morphism of the open category. -/
abbrev discHom {L : Type u} (g : Disc L) :
    (⟨⟨openBoundary g.source⟩, rfl⟩ : Open K 0 L) ⟶ ⟨⟨openBoundary g.target⟩, rfl⟩ :=
  ObjectProperty.homMk (chainClass K 0 g.cell)

/-- Two branes, the ground field as the value at all intervals, and a surface `S` with `O` outgoing
intervals acting by the sign `(-1) ^ (χ(S) - O)`. -/
abbrev signTheory : OpenTCFTOverBranes K 0 :=
  ⟨ULift.{u} Bool, traceOpenTheory K _ (-1)⟩

/-- In it a disc pairing two intervals acts by `-1`, and one multiplying two intervals by `1`. -/
theorem signTheory_act (a b c : ULift.{u} Bool) (x : K) :
    (signTheory K).theory.functor.act (discHom K (.pairing a b)) x = -x ∧
      (signTheory K).theory.functor.act (discHom K (.mult [a, b, c] le_rfl)) x = x := by
  constructor
  · refine (traceOpenTheory_act _ _).trans ?_
    refine (congrArg (· * x) (traceCount_disc (Disc.pairing a b))).trans ?_
    simp
  · refine (traceOpenTheory_act _ _).trans ?_
    refine (congrArg (· * x) (traceCount_disc (Disc.mult [a, b, c] le_rfl))).trans ?_
    simp

/-- A strip for each interval acts by `1`. -/
theorem traceCount_surfaceRelabel {L : Type u} (c : Kˣ) {α β : OpenClosedBoundary L}
    (e : BoundaryIso α β) : traceCount K c α β (surfaceRelabel K 0 e) = 1 := by
  rw [traceCount, LinearMap.comp_apply, rescaleChains_surfaceRelabel, relabel_count]

/-- Exchanging the two branes is a morphism of this theory to itself, with identities on values. -/
theorem exists_hom_swap :
    ∃ g : signTheory K ⟶ signTheory K,
      (∀ a, g.map a = ⟨!a.down⟩) ∧
        ∀ (X : Open K 0 (ULift.{u} Bool)) (x : K), g.hom.app X x = x := by
  refine ⟨⟨fun a => ⟨!a.down⟩,
    { app := fun _ => LinearMap.id
      app_mem := fun h => h
      d_app := fun _ => rfl
      app_act := fun {X Y} a (x : K) => congrArg (· * x) (traceCount_mapChains _ a.hom).symm
      app_μ := fun {X Y} (x : K) (y : K) => ?_ }⟩, fun _ => rfl, fun _ _ => rfl⟩
  have h := traceCount_surfaceRelabel K (-1) (BoundaryIso.unionMapBranes
    (fun a : ULift.{u} Bool => (⟨!a.down⟩ : ULift.{u} Bool)) X.obj.boundary Y.obj.boundary)
  exact (traceOpenTheory_μ X Y x y).trans ((one_mul (x * y)).symm.trans
    (congrArg₂ (· * ·) h.symm (traceOpenTheory_μ _ _ x y).symm))

/-- Theories of the ground field with different traces are not isomorphic, whatever the branes; so
the signs cannot be removed unless `2 = 0`. -/
theorem trace_eq_of_iso {L L' : Type u} [Nonempty L] {c c' : Kˣ}
    (e : (⟨L, traceOpenTheory K L c⟩ : OpenTCFTOverBranes K 0) ≅ ⟨L', traceOpenTheory K L' c'⟩) :
    c = c' := by
  obtain ⟨a⟩ := ‹Nonempty L›
  let X : List (L × L) → Open K 0 L := fun s => ⟨⟨openBoundary s⟩, rfl⟩
  let F : ∀ s, K →ₗ[K] K := fun s => e.hom.hom.app (X s)
  have nat : ∀ (g : Disc L) (x : K), F g.target (traceCount K c _ _ (chainClass K 0 g.cell) * x) =
      traceCount K c' _ _ (chainClass K 0 g.cell) * F g.source x := fun g x =>
    (e.hom.hom.app_act (a := X g.source) (a' := X g.target) (discHom K g) x).trans
      (congrArg (· * F g.source x) (traceCount_mapChains e.hom.map (chainClass K 0 g.cell)))
  have hp := nat (.pairing a a) 1
  have hm := nat (.mult [a, a, a] le_rfl) 1
  have hu := nat (.unit a) 1
  simp only [traceCount_disc, mul_one, one_mul, List.length_cons, List.length_nil, zero_add,
    Nat.reduceAdd, if_true] at hp hm hu
  have key : ∀ g : (⟨L, traceOpenTheory K L c⟩ : OpenTCFTOverBranes K 0) ⟶
      ⟨L, traceOpenTheory K L c⟩, g = 𝟙 _ → ∀ x : K, g.hom.app (X []) x = x := by
    rintro _ rfl x
    rfl
  have h0 : F [] 1 ≠ 0 := fun h => one_ne_zero (α := K) <| by
    have hi := key _ e.hom_inv_id 1
    exact hi.symm.trans ((congrArg (e.inv.hom.app _) h).trans (map_zero _))
  have h1 : F [] (c : K) = c * F [] 1 := by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  exact Units.ext (mul_right_cancel₀ h0 (h1.symm.trans (hp.trans (congrArg _ (hm.symm.trans hu)))))

/-- A set of branes may be sent to a single one, so morphisms need not be injective on branes. -/
theorem exists_hom_not_injective :
    ∃ (Φ Ψ : OpenTCFTOverBranes K 0) (g : Φ ⟶ Ψ), ¬ Function.Injective g.map := by
  obtain ⟨g, hg, -⟩ := exists_hom_constantOpenTheory K (fun _ : ULift.{u} Bool => PUnit.unit)
  refine ⟨_, _, g, fun h => ?_⟩
  rw [hg] at h
  exact absurd (congrArg ULift.down (@h ⟨true⟩ ⟨false⟩ rfl)) (by decide)

/-- There are theories with infinitely many branes. -/
theorem exists_infinite_branes :
    ∃ Φ : OpenTCFTOverBranes K 0, Infinite Φ.branes :=
  ⟨⟨ULift.{u} ℕ, constantOpenTheory K _⟩, inferInstanceAs (Infinite (ULift.{u} ℕ))⟩

/-- In dimension one the cohomology of a circle is a theory with two branes, with a cycle of degree
`-1` at every interval. -/
theorem exists_two_branes_circle :
    ∃ Φ : OpenTCFTOverBranes K 1, Nonempty (Φ.branes ≃ Bool) ∧ ∀ a b : Φ.branes,
      ∃ x ∈ Φ.theory.functor.deg (TCFTTests.intervalsType K 1 [(a, b)]) (-1),
        x ≠ 0 ∧ Φ.theory.functor.d _ x = 0 := by
  obtain ⟨Φ, h⟩ := TCFTTests.exists_openTCFT_dim_one K (L := ULift.{u} Bool)
  exact ⟨⟨_, Φ⟩, ⟨Equiv.ulift⟩, fun a b => (h a b).1⟩

/-- The symmetric monoidal functor of the algebra `ℚ × ℚ` is not h-split, so no theory has it,
whatever the branes. -/
theorem functor_ne_prodAlgebra (Φ : OpenTCFTOverBranes ℚ 0) :
    Φ.theory.functor ≠ (restrict (pointFunctor Φ.branes)).obj (OnePoint.ofAlgebra (ℚ × ℚ)) :=
  fun h => TCFTTests.prodAlgebra_no_openTCFT Φ.branes ⟨Φ.theory, h⟩

/-- Nothing maps from a theory with a brane to one without branes. -/
theorem isEmpty_hom_of_isEmpty (Φ Ψ : OpenTCFTOverBranes K d) [Nonempty Φ.branes]
    [IsEmpty Ψ.branes] : IsEmpty (Φ ⟶ Ψ) :=
  ⟨fun g => isEmptyElim (g.map (Classical.arbitrary Φ.branes))⟩

/-- Maps of branes of morphisms compose. -/
theorem comp_map {Φ Ψ Θ : OpenTCFTOverBranes K d} (g : Φ ⟶ Ψ) (h : Ψ ⟶ Θ) :
    (g ≫ h).map = h.map ∘ g.map ∧ (𝟙 Φ : Φ ⟶ Φ).map = id :=
  ⟨rfl, rfl⟩

end ChainFactorization.ChangeOfBranesTests

end
