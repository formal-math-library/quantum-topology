/-
Bicoloured nets are the functors on bicoloured one-manifolds that extend two nets.
-/
import Canon.Lemmas.Checks.ConformalNet.ColouredEmbedding
import Canon.Lemmas.ConformalNet.DefectFunctor

/-!
# Bicoloured nets on one-manifolds

A bicoloured interval is a smooth oriented interval with a white and a black part, one of which may
be empty, and a local coordinate where they meet.  A defect is a functor on these intervals with the
embeddings that preserve the colours and the coordinate.  Bicoloured nets are such functors on the
segments of the line, which form an equivalent category.

## Main definitions

* `ConformalNet.ColouredInterval`: the category of bicoloured intervals.
* `ConformalNet.ColouredSegment.manifolds`: the functor from segments to intervals.

## Main results

* `ConformalNet.ColouredInterval.isEquivalence_manifolds`: this functor is an equivalence.
* `ConformalNet.BicolouredNet.exists_functor_intervals`: bicoloured nets are the functors on
  bicoloured intervals that extend two nets.
* `ConformalNet.Net.exists_functor_intervals`: nets are the isotonic functors on smooth oriented
  intervals.
-/

open Set CategoryTheory VonNeumannAlgebra Checks.ConformalIntervals Filter
open scoped Manifold ContDiff Topology Fact.Manifold

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar intervalCategory biIntervalCategory
  SmoothInterval.topologicalSpace SmoothInterval.chartedSpace SmoothInterval.isManifold

local instance (I : Interval) : Fact (I.lo < I.hi) := ⟨I.lt⟩

/-- A bicoloured interval: a smooth oriented interval of one colour, or one with both colours and a
local coordinate where they meet. -/
inductive ColouredInterval
  /-- A white interval. -/
  | white (X : SmoothInterval)
  /-- A black interval. -/
  | black (X : SmoothInterval)
  /-- An interval with both colours. -/
  | both (X : BicolouredInterval)

namespace ColouredInterval

/-- The interval without its colours. -/
def interval : ColouredInterval → SmoothInterval
  | white X => X
  | black X => X
  | both X => X.interval

/-- The white part. -/
def whitePart : (X : ColouredInterval) → Set X.interval.carrier
  | white _ => univ
  | black _ => ∅
  | both X => X.white

/-- The black part. -/
def blackPart : (X : ColouredInterval) → Set X.interval.carrier
  | white _ => ∅
  | black _ => univ
  | both X => X.black

/-- The map `c` is, near `0`, the local coordinate where the two colours meet. -/
def IsCoordinate : (X : ColouredInterval) → (ℝ → X.interval.carrier) → Prop
  | white _, _ => False
  | black _, _ => False
  | both X, c => c =ᶠ[𝓝 0] X.coordinate

/-- A smooth embedding that preserves the colours and the local coordinate. -/
@[ext]
structure Emb (X Y : ColouredInterval) extends SmoothInterval.Emb X.interval Y.interval where
  /-- The white points are those that go to white ones. -/
  preimage_white : toFun ⁻¹' Y.whitePart = X.whitePart
  /-- The black points are those that go to black ones. -/
  preimage_black : toFun ⁻¹' Y.blackPart = X.blackPart
  /-- The local coordinate is preserved. -/
  coordinate : ∀ c, X.IsCoordinate c → Y.IsCoordinate (toFun ∘ c)

instance : Category ColouredInterval where
  Hom := Emb
  id X := ⟨𝟙 X.interval, rfl, rfl, fun _ h => h⟩
  comp {X Y Z} f g := ⟨(f.toEmb ≫ g.toEmb : X.interval ⟶ Z.interval), by
      show f.toFun ⁻¹' (g.toFun ⁻¹' Z.whitePart) = X.whitePart
      rw [g.preimage_white, f.preimage_white], by
      show f.toFun ⁻¹' (g.toFun ⁻¹' Z.blackPart) = X.blackPart
      rw [g.preimage_black, f.preimage_black], fun c h => g.coordinate _ (f.coordinate c h)⟩

/-- The white intervals. -/
def whites : SmoothInterval ⥤ ColouredInterval where
  obj := white
  map f := ⟨f, rfl, rfl, fun _ h => h.elim⟩

/-- The black intervals. -/
def blacks : SmoothInterval ⥤ ColouredInterval where
  obj := black
  map f := ⟨f, rfl, rfl, fun _ h => h.elim⟩

/-- An embedding preserves the orientation. -/
def Preserves {X Y : ColouredInterval} (f : X ⟶ Y) : Prop :=
  X.interval.orientation.Preserves Y.interval.orientation f.toFun

end ColouredInterval

namespace ColouredSegment

/-- A bicoloured segment as a bicoloured interval. -/
def manifold : ColouredSegment → ColouredInterval
  | white K => .white (toSmooth.obj K)
  | black K => .black (toSmooth.obj K)
  | both I => .both (bicolouredSegment I)

/-- An embedding in a segment with both colours, as one of smooth intervals. -/
def smoothEmb {K : Interval} {I : BiInterval} (f : Interval.Emb K I.toInterval) :
    SmoothInterval.Emb (toSmooth.obj K) (orientedSegment I) :=
  let g := toSmooth.map (X := K) (Y := I.toInterval) f
  ⟨g.toFun, g.contMDiff, g.injective, g.injective_mfderiv⟩

/-- An embedding of bicoloured segments as one of bicoloured intervals. -/
def manifoldMap : {X Y : ColouredSegment} → (X ⟶ Y) → (X.manifold ⟶ Y.manifold)
  | white _, white _, f => ⟨toSmooth.map f.toEmb, f.preimage_white, f.preimage_black,
      fun _ h => h.elim⟩
  | black _, black _, f => ⟨toSmooth.map f.toEmb, f.preimage_white, f.preimage_black,
      fun _ h => h.elim⟩
  | both _, both _, f =>
      let g := toBicoloured.map (bothEquiv f)
      ⟨g.toEmb, g.preimage_white, g.preimage_black, fun c h => by
        filter_upwards [h, g.coordinate_eq] with t h1 h2
        exact (congrArg g.toFun h1).trans h2⟩
  | white _, both _, f => ⟨smoothEmb f.toEmb, f.preimage_white, f.preimage_black,
      fun _ h => h.elim⟩
  | black _, both _, f => ⟨smoothEmb f.toEmb, f.preimage_white, f.preimage_black,
      fun _ h => h.elim⟩
  | white _, black _, f => (isEmpty_white_black.false f).elim
  | black _, white _, f => (isEmpty_black_white.false f).elim
  | both _, white _, f => (isEmpty_both_white.false f).elim
  | both _, black _, f => (isEmpty_both_black.false f).elim

/-- The functor from bicoloured segments to bicoloured intervals. -/
def manifolds : ColouredSegment ⥤ ColouredInterval where
  obj := manifold
  map := manifoldMap
  map_id
    | white _ => rfl
    | black _ => rfl
    | both _ => rfl
  map_comp {X Y Z} f g := by
    match X, Y, Z, f, g with
    | white _, white _, white _, f, g => rfl
    | black _, black _, black _, f, g => rfl
    | white _, white _, both _, f, g => rfl
    | black _, black _, both _, f, g => rfl
    | white _, both _, both _, f, g => rfl
    | black _, both _, both _, f, g => rfl
    | both _, both _, both _, f, g => rfl
    | white _, black _, _, f, _ => exact (isEmpty_white_black.false f).elim
    | black _, white _, _, f, _ => exact (isEmpty_black_white.false f).elim
    | both _, white _, _, f, _ => exact (isEmpty_both_white.false f).elim
    | both _, black _, _, f, _ => exact (isEmpty_both_black.false f).elim
    | white _, white _, black _, _, g => exact (isEmpty_white_black.false g).elim
    | black _, black _, white _, _, g => exact (isEmpty_black_white.false g).elim
    | _, both _, white _, _, g => exact (isEmpty_both_white.false g).elim
    | _, both _, black _, _, g => exact (isEmpty_both_black.false g).elim

instance : manifolds.Faithful where
  map_injective {X Y f g} h := by
    have key : ∀ {f g : X ⟶ Y}, f.toFun = g.toFun → f = g := fun h =>
      ColouredSegment.Emb.ext (Interval.Emb.ext h)
    match X, Y, f, g with
    | white _, white _, f, g => exact key (congrArg (fun k : ColouredInterval.Emb _ _ => k.toFun) h)
    | black _, black _, f, g => exact key (congrArg (fun k : ColouredInterval.Emb _ _ => k.toFun) h)
    | both _, both _, f, g => exact key (congrArg (fun k : ColouredInterval.Emb _ _ => k.toFun) h)
    | white _, both _, f, g => exact key (congrArg (fun k : ColouredInterval.Emb _ _ => k.toFun) h)
    | black _, both _, f, g => exact key (congrArg (fun k : ColouredInterval.Emb _ _ => k.toFun) h)
    | white _, black _, f, _ => exact (isEmpty_white_black.false f).elim
    | black _, white _, f, _ => exact (isEmpty_black_white.false f).elim
    | both _, white _, f, _ => exact (isEmpty_both_white.false f).elim
    | both _, black _, f, _ => exact (isEmpty_both_black.false f).elim

/-- A smooth embedding of segments as one of intervals. -/
theorem exists_toFun_eq {K L : Interval} (f : toSmooth.obj K ⟶ toSmooth.obj L) :
    ∃ g : Interval.Emb K L, g.toFun = f.toFun :=
  have := isEquivalence_toSmooth
  ⟨toSmooth.preimage f, congrArg SmoothInterval.Emb.toFun (toSmooth.map_preimage f)⟩

instance : manifolds.Full where
  map_surjective {X Y} f := by
    match X, Y, f with
    | white K, white L, f =>
      obtain ⟨g, hg⟩ := exists_toFun_eq f.toEmb
      exact ⟨whites.map g, ColouredInterval.Emb.ext hg⟩
    | black K, black L, f =>
      obtain ⟨g, hg⟩ := exists_toFun_eq f.toEmb
      exact ⟨blacks.map g, ColouredInterval.Emb.ext hg⟩
    | both I, both J, f =>
      have := isEquivalence_toBicoloured
      let f' : bicolouredSegment I ⟶ bicolouredSegment J :=
        ⟨f.toEmb, f.preimage_white, f.preimage_black, f.coordinate _ EventuallyEq.rfl⟩
      exact ⟨bothEquiv.symm (toBicoloured.preimage (X := I) (Y := J) f'), ColouredInterval.Emb.ext
        (congrArg (fun k : BicolouredInterval.Emb _ _ => k.toFun) (toBicoloured.map_preimage f'))⟩
    | white K, both I, f =>
      obtain ⟨g, hg, -⟩ := (existsUnique_whiteEmb_iff f.toEmb).2
        ⟨f.preimage_white, f.preimage_black⟩
      exact ⟨whiteEquiv.symm g, ColouredInterval.Emb.ext hg⟩
    | black K, both I, f =>
      obtain ⟨g, hg, -⟩ := (existsUnique_blackEmb_iff f.toEmb).2
        ⟨f.preimage_white, f.preimage_black⟩
      exact ⟨blackEquiv.symm g, ColouredInterval.Emb.ext hg⟩
    | white K, black L, f => exact (f.preimage_white.superset (mem_univ ⟨K.lo, K.lo_mem⟩)).elim
    | black K, white L, f => exact (f.preimage_black.superset (mem_univ ⟨K.lo, K.lo_mem⟩)).elim
    | both I, white L, f =>
      obtain ⟨x, hx⟩ := (bicolouredSegment I).nontrivial_black.nonempty
      exact (f.preimage_black.superset hx).elim
    | both I, black L, f =>
      obtain ⟨x, hx⟩ := (bicolouredSegment I).nontrivial_white.nonempty
      exact (f.preimage_white.superset hx).elim

/-- An embedding of segments reverses the orientation when it is not increasing. -/
theorem preserves_neg_toSmooth_iff {K L : Interval} (f : Interval.Emb K L) :
    (toSmooth.obj K).orientation.Preserves (-(toSmooth.obj L).orientation) f.toFun ↔
      ¬ f.IsPreserving := by
  refine ⟨fun h hf => ((preserves_toSmooth_iff f).2 hf ⟨K.lo, K.lo_mem⟩).not_neg (h _),
    fun hf (x : Icc K.lo K.hi) => ?_⟩
  obtain ⟨F, hF, h⟩ := f.exists_extension
  have ha := f.isPreserving_or_strictAnti.resolve_left hf
  have hd : derivWithin F (Icc K.lo K.hi) x = deriv F x :=
    (hF.differentiable (by simp) x).derivWithin (uniqueDiffOn_Icc K.lt x x.2)
  have hx : deriv F x ≤ 0 := hd ▸ AntitoneOn.derivWithin_nonpos fun s hs t ht hst => by
    rw [(h ⟨s, hs⟩).1, (h ⟨t, ht⟩).1]
    exact ha.antitone (show (⟨s, hs⟩ : K.carrier) ≤ ⟨t, ht⟩ from hst)
  exact preservesAt_neg_of_neg hF (fun x => (h x).1) (hx.lt_of_ne (h x).2)

/-- A segment of one colour in one of both colours preserves the orientation when it is increasing
exactly if the other is oriented as the line. -/
theorem preserves_smoothEmb_iff {K : Interval} {I : BiInterval}
    (f : Interval.Emb K I.toInterval) :
    (toSmooth.obj K).orientation.Preserves (orientedSegment I).orientation f.toFun ↔
      (f.IsPreserving ↔ I.positive = true) := by
  let o := (toSmooth.obj I.toInterval).orientation
  show (toSmooth.obj K).orientation.Preserves (if I.positive then o else -o) f.toFun ↔ _
  cases I.positive
  · simpa using preserves_neg_toSmooth_iff f
  · simpa using preserves_toSmooth_iff f

/-- The functor from segments to intervals respects orientations. -/
theorem preserves_manifolds_iff {X Y : ColouredSegment} (f : X ⟶ Y) :
    ColouredInterval.Preserves (manifolds.map f) ↔ Preserves f := by
  match X, Y, f with
  | white _, white _, f =>
    exact (preserves_toSmooth_iff f.toEmb).trans (iff_true_right Iff.rfl).symm
  | black _, black _, f =>
    exact (preserves_toSmooth_iff f.toEmb).trans (iff_true_right Iff.rfl).symm
  | both I, both J, f =>
    exact (preserves_toBicoloured_iff (bothEquiv f)).trans (preserves_both_iff f).symm
  | white _, both _, f =>
    exact (preserves_smoothEmb_iff f.toEmb).trans (preserves_white_iff f).symm
  | black _, both _, f =>
    exact (preserves_smoothEmb_iff f.toEmb).trans (preserves_black_iff f).symm
  | white _, black _, f => exact (isEmpty_white_black.false f).elim
  | black _, white _, f => exact (isEmpty_black_white.false f).elim
  | both _, white _, f => exact (isEmpty_both_white.false f).elim
  | both _, black _, f => exact (isEmpty_both_black.false f).elim

end ColouredSegment

namespace ColouredInterval

variable {X Y Z : ColouredInterval}

theorem Preserves.comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : Preserves f) (hg : Preserves g) :
    Preserves (f ≫ g) := fun x =>
  (hg (f.toFun x)).comp (hf x) (g.contMDiff.mdifferentiableAt (by simp))
    (f.contMDiff.mdifferentiableAt (by simp))

theorem Preserves.inv {e : X ≅ Y} (he : Preserves e.hom) : Preserves e.inv := fun y => by
  have h (z) : e.hom.toFun (e.inv.toFun z) = z :=
    congrArg (fun f : Emb Y Y => f.toFun z) e.inv_hom_id
  have h1 := (he (e.inv.toFun y)).of_comp_right (ψ := e.inv.toFun) (o'' := X.interval.orientation)
    ?_ (e.inv.contMDiff.mdifferentiableAt (by simp)) (e.hom.contMDiff.mdifferentiableAt (by simp))
  · rwa [h] at h1
  · rw [show e.inv.toFun ∘ e.hom.toFun = id from
      congrArg (fun f : Emb X X => f.toFun) e.hom_inv_id]
    exact Manifold.Orientation.preservesAt_id _ _

/-- Orientations may be compared after isomorphisms that preserve them. -/
theorem preserves_conj_iff {X' Y' : ColouredInterval} {e : X' ≅ X} {e' : Y' ≅ Y}
    (he : Preserves e.hom) (he' : Preserves e'.hom) {f : X ⟶ Y} :
    Preserves (e.hom ≫ f ≫ e'.inv) ↔ Preserves f :=
  ⟨fun h => by simpa using he.inv.comp (h.comp he'), fun h => he.comp (h.comp he'.inv)⟩

/-- The intervals with both colours. -/
def boths : BicolouredInterval ⥤ ColouredInterval where
  obj := both
  map f := ⟨f.toEmb, f.preimage_white, f.preimage_black, fun c h => by
    filter_upwards [h, f.coordinate_eq] with t h1 h2
    exact (congrArg f.toFun h1).trans h2⟩

/-- A bicoloured segment isomorphic to a bicoloured interval. -/
def segment : ColouredInterval → ColouredSegment
  | white X => .white (exists_iso_preserves X).choose
  | black X => .black (exists_iso_preserves X).choose
  | both X => .both (exists_bicoloured_iso_preserves X).choose

/-- The isomorphism from the segment to the interval. -/
def segmentIso : (X : ColouredInterval) → (ColouredSegment.manifolds.obj X.segment ≅ X)
  | white X => whites.mapIso (exists_iso_preserves X).choose_spec.choose
  | black X => blacks.mapIso (exists_iso_preserves X).choose_spec.choose
  | both X => boths.mapIso (exists_bicoloured_iso_preserves X).choose_spec.choose

theorem preserves_segmentIso : (X : ColouredInterval) → Preserves X.segmentIso.hom
  | white X => (exists_iso_preserves X).choose_spec.choose_spec
  | black X => (exists_iso_preserves X).choose_spec.choose_spec
  | both X => (exists_bicoloured_iso_preserves X).choose_spec.choose_spec

instance : ColouredSegment.manifolds.EssSurj := ⟨fun X => ⟨X.segment, ⟨X.segmentIso⟩⟩⟩

/-- **Bicoloured segments form a category equivalent to that of bicoloured intervals.** -/
instance isEquivalence_manifolds : ColouredSegment.manifolds.IsEquivalence where

/-- The functor that takes each bicoloured interval to a segment with the same orientation. -/
def segments : ColouredInterval ⥤ ColouredSegment where
  obj := segment
  map {X Y} f := ColouredSegment.manifolds.preimage (X.segmentIso.hom ≫ f ≫ Y.segmentIso.inv)
  map_id X := ColouredSegment.manifolds.map_injective (by simp)
  map_comp f g := ColouredSegment.manifolds.map_injective (by simp)

theorem preserves_segments_map_iff (f : X ⟶ Y) :
    ColouredSegment.Preserves (segments.map f) ↔ Preserves f := by
  rw [← ColouredSegment.preserves_manifolds_iff, segments, ColouredSegment.manifolds.map_preimage]
  exact preserves_conj_iff X.preserves_segmentIso Y.preserves_segmentIso

/-- A bicoloured segment is isomorphic to the one chosen for it. -/
def segmentsIso : ColouredSegment.manifolds ⋙ segments ≅ 𝟭 ColouredSegment :=
  NatIso.ofComponents
    (fun S => ColouredSegment.manifolds.preimageIso (ColouredSegment.manifolds.obj S).segmentIso)
    fun f => ColouredSegment.manifolds.map_injective (by simp [segments])

open ColouredSegment

/-- The functor `F` on bicoloured intervals is isotonic on white intervals, on black ones and on
those with both colours, and takes embeddings to homomorphisms or antihomomorphisms as the
orientations say. -/
structure IsIsotonic (F : ColouredInterval ⥤ OperatorAlgebra) : Prop where
  /-- Homomorphisms and antihomomorphisms are as the orientations say. -/
  oriented : ∀ {X Y : ColouredInterval} (f : X ⟶ Y), IsOrientedHom (Preserves f) (F.map f).1
  /-- Isotony on white intervals. -/
  white : ∀ {X Y : SmoothInterval} (f : white X ⟶ white Y), Function.Injective (F.map f).1
  /-- Isotony on black intervals. -/
  black : ∀ {X Y : SmoothInterval} (f : black X ⟶ black Y), Function.Injective (F.map f).1
  /-- Isotony on the intervals with both colours. -/
  both : ∀ {X Y : BicolouredInterval} (f : both X ⟶ both Y), Function.Injective (F.map f).1

end ColouredInterval

/-- A functor is determined by its composite with an equivalence, up to a unique isomorphism. -/
theorem existsUnique_iso_comp {C D E : Type*} [Category* C] [Category* D] [Category* E]
    (T : C ⥤ D) [T.IsEquivalence] {F F' : D ⥤ E} {G : C ⥤ E} (φ : T ⋙ F ≅ G) (φ' : T ⋙ F' ≅ G) :
    ∃! ψ : F ≅ F', Functor.isoWhiskerLeft T ψ ≪≫ φ' = φ := by
  let W := (Functor.whiskeringLeft _ _ E).obj T
  let θ : W.obj F ≅ W.obj F' := φ ≪≫ φ'.symm
  have hθ : θ.hom ≫ φ'.hom = φ.hom := by
    show (φ.hom ≫ φ'.inv) ≫ φ'.hom = φ.hom
    simp
  refine ⟨W.preimageIso θ, Iso.ext ?_, fun ψ h => Iso.ext (W.map_injective ?_)⟩
  · show W.map (W.preimage θ.hom) ≫ φ'.hom = φ.hom
    rw [W.map_preimage, hθ]
  · refine .trans ?_ (W.map_preimage θ.hom).symm
    rw [← cancel_mono φ'.hom, hθ]
    exact congrArg Iso.hom h

open ColouredSegment

/-- The net of a functor on segments. -/
def Net.ofFunctor (G : Interval ⥤ OperatorAlgebra)
    (ho : ∀ {K L : Interval} (f : K ⟶ L), IsOrientedHom (Interval.Emb.IsPreserving f) (G.map f).1)
    (hi : ∀ {K L : Interval} (f : K ⟶ L), Function.Injective (G.map f).1) : Net where
  alg K := (G.obj K).alg
  map f := (G.map f).1
  map_one f := (ho f).map_one
  map_star f := (ho f).map_star
  map_mul f := (ho f).map_mul
  map_mul_rev f := (ho f).map_mul_rev
  map_normal f := (ho f).normal
  map_injective := hi
  map_id K x := LinearMap.congr_fun (congrArg Subtype.val (G.map_id K)) x
  map_comp g f x := LinearMap.congr_fun (congrArg Subtype.val (G.map_comp f g)) x

/-- **Bicoloured nets are the functors on bicoloured intervals that extend two nets**: on segments
each such functor is a bicoloured net, between the nets that it is on white and on black ones, and
each bicoloured net is that of such a functor, which is unique up to a unique isomorphism. -/
theorem BicolouredNet.exists_functor_intervals :
    (∀ F : ColouredInterval ⥤ OperatorAlgebra, ColouredInterval.IsIsotonic F →
      ∃ (A B : Net) (D : BicolouredNet A B), D.functor = manifolds ⋙ F) ∧
    ∀ {A B : Net} (D : BicolouredNet A B), ∃ F : ColouredInterval ⥤ OperatorAlgebra,
      ColouredInterval.IsIsotonic F ∧ ∃ φ : manifolds ⋙ F ≅ D.functor,
        (∀ S, IsOrientedHom True (φ.hom.app S).1) ∧
          ∀ (F' : ColouredInterval ⥤ OperatorAlgebra) (φ' : manifolds ⋙ F' ≅ D.functor),
            ∃! ψ : F ≅ F', Functor.isoWhiskerLeft manifolds ψ ≪≫ φ' = φ := by
  refine ⟨fun F hF => ?_, fun {A B} D => ?_⟩
  · have ho {X Y : ColouredSegment} (f : X ⟶ Y) :
        IsOrientedHom (Preserves f) (F.map (manifolds.map f)).1 :=
      (hF.oriented _).congr (preserves_manifolds_iff f).symm
    let A : Net := .ofFunctor (whites ⋙ manifolds ⋙ F)
      (fun f => (ho (whites.map f)).congr (iff_true_right Iff.rfl).symm) fun f => hF.white _
    let B : Net := .ofFunctor (blacks ⋙ manifolds ⋙ F)
      (fun f => (ho (blacks.map f)).congr (iff_true_right Iff.rfl).symm) fun f => hF.black _
    obtain ⟨D, -, hD⟩ := (BicolouredNet.bijOn_functor A B).surjOn
      (show manifolds ⋙ F ∈ {F | Extends A B F} from ⟨rfl, rfl, ho, fun f => hF.both _⟩)
    exact ⟨A, B, D, hD⟩
  · refine ⟨ColouredInterval.segments ⋙ D.functor, ⟨fun f => (D.extends.oriented _).congr
      (ColouredInterval.preserves_segments_map_iff f).symm, fun f => A.map_injective _,
      fun f => B.map_injective _, fun f => D.map_injective _⟩,
      Functor.isoWhiskerRight ColouredInterval.segmentsIso D.functor, fun S => ?_,
      fun F' φ' => ?_⟩
    · refine (D.extends.oriented (ColouredInterval.segmentsIso.hom.app S)).congr
        (iff_of_true trivial ?_)
      rw [← preserves_manifolds_iff]
      refine cast (congrArg ColouredInterval.Preserves ?_)
        (manifolds.obj S).preserves_segmentIso
      exact (manifolds.map_preimage _).symm
    · exact existsUnique_iso_comp manifolds _ φ'

/-- The functor `F` on smooth oriented intervals is isotonic: the embeddings go to injective maps,
homomorphisms when they preserve the orientation and antihomomorphisms otherwise. -/
def IsIsotonic (F : SmoothInterval ⥤ OperatorAlgebra) : Prop :=
  ∀ {X Y : SmoothInterval} (f : X ⟶ Y), Function.Injective (F.map f).1 ∧
    IsOrientedHom (X.orientation.Preserves Y.orientation f.toFun) (F.map f).1

/-- **Nets are the isotonic functors on smooth oriented intervals**: on segments each such functor
is a net, and each net is that of such a functor, which is unique up to a unique isomorphism. -/
theorem Net.exists_functor_intervals :
    (∀ F : SmoothInterval ⥤ OperatorAlgebra, IsIsotonic F →
      ∃ A : Net, A.functor = toSmooth ⋙ F) ∧
    ∀ A : Net, ∃ F : SmoothInterval ⥤ OperatorAlgebra,
      IsIsotonic F ∧ ∃ φ : toSmooth ⋙ F ≅ A.functor,
        (∀ I, IsOrientedHom True (φ.hom.app I).1) ∧
          ∀ (F' : SmoothInterval ⥤ OperatorAlgebra) (φ' : toSmooth ⋙ F' ≅ A.functor),
            ∃! ψ : F ≅ F', Functor.isoWhiskerLeft toSmooth ψ ≪≫ φ' = φ := by
  refine ⟨fun F hF => ⟨.ofFunctor (toSmooth ⋙ F) (fun f => (hF (toSmooth.map f)).2.congr
    (preserves_toSmooth_iff f).symm) fun f => (hF (toSmooth.map f)).1, rfl⟩, fun A => ?_⟩
  obtain ⟨F, hF, φ, hφ, -⟩ := BicolouredNet.exists_functor_intervals.2 (.identity A)
  have := isEquivalence_toSmooth
  let w := ColouredInterval.whites
  exact ⟨w ⋙ F, fun f => ⟨hF.white (w.map f), hF.oriented (w.map f)⟩,
    Functor.isoWhiskerLeft whites φ, fun I => hφ (.white I),
    fun F' φ' => existsUnique_iso_comp toSmooth _ φ'⟩

end ConformalNet
