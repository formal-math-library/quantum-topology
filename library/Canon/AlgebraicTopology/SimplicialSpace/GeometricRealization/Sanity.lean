import Canon.AlgebraicTopology.SimplicialSpace.GeometricRealization
import Canon.Lemmas.Topology.TopCatCoend
import Canon.Topology.FiberBundle.Principal.Widening.CheckCompactlyGeneratedProduct
import Mathlib.Topology.Instances.RatLemmas

/-!
# Tests for the geometric realization of simplicial spaces

The first tests compute the realization and its skeleta on the constant simplicial spaces at a
point and at the empty space, and exercise degeneracy and Reedy cofibrancy.

The later sections test the realization bifunctor `(m, n) ↦ X_m × Δ^n` and its coend `|X|` on
points and on spaces that are not trivial:

* the bifunctor acts by `(x, u) ↦ (θ^* x, u)` and `(x, u) ↦ (x, θ_* u)`, so that the coend
  identifies the classes `|θ^* x, u|` and `|x, θ_* u|`; every point of `|X|` is a class, two
  classes agree exactly when the generated equivalence relation relates them, and a map of
  simplicial spaces sends `|x, u|` to `|φ x, u|`;
* the topology of `|X|` is the quotient topology of the disjoint union of the `X_q × Δ^q`, which
  is the union topology of the skeletal filtration;
* `|const X| ≅ X` for every space `X`, by `|x, u| ↦ x`, naturally in `X`;
* `|Δ[n]| ≅ Δ^n` for the standard simplices as discrete simplicial spaces, by `|s, v| ↦ s_* v`;
* for compactly generated levels the products `X_q × Δ^q` and the realization are compactly
  generated, so nothing changes when the products are formed among compactly generated spaces.
-/

universe u

section

open CategoryTheory Limits MonoidalCategory Opposite Simplicial SimplexCategory

namespace CategoryTheory.SimplicialObject.Sanity

/-- The coend of `X_j × Δ^{I j}` for `X` constant at a point, when the shape has an
object `t` receiving a map from every object and `Δ^{I t}` is a point, is a point. -/
theorem coend_const_punit {J : Type} [SmallCategory J] (I : J ⥤ SimplexCategory) (t : J)
    (f : ∀ j, j ⟶ t) (hS : Subsingleton (toTop.{u}.obj (I.obj t)))
    (hN : Nonempty (toTop.{u}.obj (I.obj t))) :
    Nonempty (coend ((realizationBifunctor I).obj
      ((Functor.const Jᵒᵖ).obj (TopCat.of PUnit.{u + 1}))) ≅ TopCat.of PUnit.{u + 1}) := by
  let F := (realizationBifunctor I).obj ((Functor.const Jᵒᵖ).obj (TopCat.of PUnit.{u + 1}))
  let x0 : PUnit.{u + 1} × toTop.{u}.obj (I.obj t) := (PUnit.unit, Classical.arbitrary _)
  have := hS
  have := hN
  refine ⟨{ hom := TopCat.isTerminalPUnit.from _
            inv := TopCat.ofHom (ContinuousMap.const _ (coend.ι F t x0))
            hom_inv_id := ?_
            inv_hom_id := TopCat.isTerminalPUnit.hom_ext _ _ }⟩
  refine coend.hom_ext fun j ↦ ?_
  ext p
  have h := ConcreteCategory.congr_hom (coend.condition F (f j)) p
  change coend.ι F t x0 = coend.ι F j p
  refine Eq.trans ?_ h.symm
  exact congrArg (fun y ↦ coend.ι F t y)
    (Subsingleton.elim (α := PUnit.{u + 1} × toTop.{u}.obj (I.obj t)) _ _)

/-- The coend of `X_j × Δ^{I j}` for `X` constant at the empty space is empty. -/
theorem isEmpty_coend_const_pempty {J : Type} [SmallCategory J] (I : J ⥤ SimplexCategory) :
    IsEmpty (coend ((realizationBifunctor I).obj
      ((Functor.const Jᵒᵖ).obj (TopCat.of PEmpty.{u + 1}))) : TopCat.{u}) := by
  let g := coend.desc (F := (realizationBifunctor I).obj
      ((Functor.const Jᵒᵖ).obj (TopCat.of PEmpty.{u + 1})))
    (fun a ↦ CartesianMonoidalCategory.fst (TopCat.of PEmpty.{u + 1}) (toTop.{u}.obj (I.obj a)))
    (fun a _ _ ↦ by
      ext p
      exact PEmpty.elim
        (CartesianMonoidalCategory.fst (TopCat.of PEmpty.{u + 1}) (toTop.{u}.obj (I.obj a)) p))
  exact ⟨fun x ↦ PEmpty.elim (g x)⟩

/-- The topological `0`-simplex has at most one point. -/
theorem subsingleton_toTop_zero : Subsingleton (toTop.{u}.obj ⦋0⦌) :=
  ⟨fun ⟨a⟩ ⟨b⟩ ↦ congrArg ULift.up (Subsingleton.elim a b)⟩

/-- The topological `0`-simplex is nonempty. -/
theorem nonempty_toTop_zero : Nonempty (toTop.{u}.obj ⦋0⦌) :=
  ⟨⟨Classical.arbitrary (toTop₀.obj ⦋0⦌)⟩⟩

/-- The realization of the constant simplicial space at a point is a point (May, Lemma 11.8). -/
theorem geometricRealization_const_punit :
    Nonempty (geometricRealization.obj
      ((SimplicialObject.const TopCat.{u}).obj (TopCat.of PUnit.{u + 1})) ≅
        TopCat.of PUnit.{u + 1}) :=
  coend_const_punit (𝟭 SimplexCategory) ⦋0⦌ (fun j ↦ isTerminalZero.from j)
    subsingleton_toTop_zero nonempty_toTop_zero

/-- The realization of the empty simplicial space is empty (no basepoint is adjoined). -/
theorem geometricRealization_const_pempty :
    IsEmpty (geometricRealization.obj
      ((SimplicialObject.const TopCat.{u}).obj (TopCat.of PEmpty.{u + 1}))) :=
  isEmpty_coend_const_pempty (𝟭 SimplexCategory)

/-- Every skeleton `Sk_n|*|` of the realization of the constant point is a point. -/
theorem realizationSkeleton_const_punit (n : ℕ) :
    Nonempty ((realizationSkeleton n).obj
      ((SimplicialObject.const TopCat.{u}).obj (TopCat.of PUnit.{u + 1})) ≅
        TopCat.of PUnit.{u + 1}) :=
  coend_const_punit (Truncated.inclusion n) ⟨⦋0⦌, Nat.zero_le n⟩
    (fun j ↦ ObjectProperty.homMk (isTerminalZero.from j.obj))
    subsingleton_toTop_zero nonempty_toTop_zero

/-- Every skeleton `Sk_n|∅|` of the realization of the empty simplicial space is empty. -/
theorem realizationSkeleton_const_pempty (n : ℕ) :
    IsEmpty ((realizationSkeleton n).obj
      ((SimplicialObject.const TopCat.{u}).obj (TopCat.of PEmpty.{u + 1}))) :=
  isEmpty_coend_const_pempty (Truncated.inclusion n)

/-- The filtration maps are compatible: `Sk_n|X| ⟶ Sk_{n+1}|X| ⟶ |X|` is `Sk_n|X| ⟶ |X|`. -/
theorem realizationSkeletonMap_comp_ι (n : ℕ) (X : SimplicialObject TopCat.{u}) :
    realizationSkeletonMap n X ≫ realizationSkeletonι (n + 1) X = realizationSkeletonι n X :=
  coend.hom_ext fun j ↦ by
    simp only [realizationSkeletonMap, realizationSkeletonι]
    erw [reassoc_of% coend.ι_desc, coend.ι_desc, coend.ι_desc]; rfl

/-- For the constant point, every map `Sk_n|*| ⟶ |*|` is a homeomorphism (both are points). -/
theorem isIso_realizationSkeletonι_const_punit (n : ℕ) :
    IsIso (realizationSkeletonι n
      ((SimplicialObject.const TopCat.{u}).obj (TopCat.of PUnit.{u + 1}))) := by
  obtain ⟨e₁⟩ := realizationSkeleton_const_punit.{u} n
  obtain ⟨e₂⟩ := geometricRealization_const_punit.{u}
  rw [show realizationSkeletonι n _ = e₁.hom ≫ e₂.inv by
    rw [← cancel_mono e₂.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact TopCat.isTerminalPUnit.hom_ext _ _]
  infer_instance

/-- The latching object `L_0 X` is initial (every map out of `[0]` is a monomorphism, so
the latching weight at `0` is empty). -/
theorem isInitial_latchingObject_zero (X : SimplicialObject TopCat.{u}) :
    Nonempty (IsInitial (latchingObject 0 X)) := by
  have : IsEmpty (latchingWeight 0).Elements := ⟨fun ⟨_, f, hf⟩ ↦ hf (by
    rw [SimplexCategory.mono_iff_injective]
    intro a b _
    exact Subsingleton.elim (α := Fin 1) a b)⟩
  exact ⟨IsTerminal.unop (C := TopCat.{u})
    (X := limit (CategoryOfElements.π (latchingWeight 0) ⋙ X.op))
    (IsTerminal.ofUniqueHom
      (fun Z ↦ limit.lift _ ⟨Z,
        { app j := isEmptyElim j
          naturality j := isEmptyElim j }⟩)
      (fun _ _ ↦ limit.hom_ext fun j ↦ isEmptyElim j))⟩

/-- A simplicial space degenerate in dimension `0` and above has empty space of `0`-simplices. -/
theorem isEmpty_of_isDegenerateFrom_zero (X : SimplicialObject TopCat.{u})
    (h : X.IsDegenerateFrom 0) : IsEmpty (X _⦋0⦌) := by
  refine ⟨fun x ↦ ?_⟩
  have hx : x ∈ SSet.degenerate
      (((SimplicialObject.whiskering _ _).obj (forget TopCat.{u})).obj X) 0 :=
    (h 0 le_rfl) ▸ trivial
  rw [SSet.degenerate_zero] at hx
  exact hx

/-- The constant simplicial space at a point is not degenerate in dimension `0` and above. -/
theorem not_isDegenerateFrom_zero_const_punit :
    ¬ ((SimplicialObject.const TopCat.{u}).obj (TopCat.of PUnit.{u + 1})).IsDegenerateFrom 0 :=
  fun h ↦ @IsEmpty.false _ (isEmpty_of_isDegenerateFrom_zero _ h) PUnit.unit

/-- The empty simplicial space is degenerate in dimension `0` and above (it has no simplices). -/
theorem isDegenerateFrom_zero_const_pempty :
    ((SimplicialObject.const TopCat.{u}).obj (TopCat.of PEmpty.{u + 1})).IsDegenerateFrom 0 :=
  fun _ _ ↦ Set.eq_univ_of_forall fun (x : PEmpty.{u + 1}) ↦ PEmpty.elim x

/-- Each boundary inclusion `|∂Δ[n]| ⟶ |Δ[n]|` is a Quillen cofibration. -/
theorem boundary_mem_quillenCofibrations (n : ℕ) :
    TopCat.quillenCofibrations (SSet.toTop.{u}.map (∂Δ[n].ι)) :=
  MorphismProperty.le_llp_rlp _ _ (MorphismProperty.ofHoms.mk n)

/-- A Reedy cofibrant simplicial space has cofibrant space of `0`-simplices: `∅ ⟶ X_0` is a
Quillen cofibration. -/
theorem quillenCofibrations_of_isReedyCofibrant (X : SimplicialObject TopCat.{u})
    (hX : X.IsReedyCofibrant) :
    TopCat.quillenCofibrations (TopCat.isInitialPEmpty.{u}.to (X _⦋0⦌)) := by
  obtain ⟨hL⟩ := isInitial_latchingObject_zero X
  have : IsIso (TopCat.isInitialPEmpty.{u}.to (latchingObject 0 X)) :=
    ⟨⟨hL.to _, TopCat.isInitialPEmpty.hom_ext _ _, hL.hom_ext _ _⟩⟩
  rw [show TopCat.isInitialPEmpty.to (X _⦋0⦌) =
    TopCat.isInitialPEmpty.to (latchingObject 0 X) ≫ latchingMap 0 X from
      TopCat.isInitialPEmpty.hom_ext _ _]
  exact MorphismProperty.comp_mem (TopCat.generatingCofibrations.{u}.rlp.llp) _ _
    (MorphismProperty.llp_of_isIso _ _) (hX 0)

/-- The empty simplicial space is Reedy cofibrant (every latching map is a homeomorphism). -/
theorem isReedyCofibrant_const_pempty :
    ((SimplicialObject.const TopCat.{u}).obj (TopCat.of PEmpty.{u + 1})).IsReedyCofibrant :=
  fun n ↦ by
    have : IsIso (latchingMap n
        ((SimplicialObject.const TopCat.{u}).obj (TopCat.of PEmpty.{u + 1}))) :=
      ⟨⟨TopCat.isInitialPEmpty.to _, by
        ext x
        exact PEmpty.elim (latchingMap n
          ((SimplicialObject.const TopCat.{u}).obj (TopCat.of PEmpty.{u + 1})) x),
        TopCat.isInitialPEmpty.hom_ext _ _⟩⟩
    exact MorphismProperty.llp_of_isIso _ _

/-- For `n ≥ 1` the latching map `L_n ⟶ *` of the constant point is a homeomorphism, the
latching weight's category of elements having the terminal object `[n] ⟶ [0]`. -/
theorem isIso_latchingMap_succ_const_punit (n : ℕ) :
    IsIso (latchingMap (n + 1)
      ((SimplicialObject.const TopCat.{u}).obj (TopCat.of PUnit.{u + 1}))) := by
  let X := (SimplicialObject.const TopCat.{u}).obj (TopCat.of PUnit.{u + 1})
  let F := CategoryOfElements.π (latchingWeight (n + 1)) ⋙ X.op
  let t : (latchingWeight (n + 1)).Elements :=
    ⟨op (op ⦋0⦌), isTerminalZero.from _, fun h ↦ by
      rw [SimplexCategory.mono_iff_injective] at h
      have := h (a₁ := 0) (a₂ := Fin.last _) (Subsingleton.elim (α := Fin 1) _ _)
      simp [Fin.ext_iff] at this⟩
  let s : TopCat.of PUnit.{u + 1} ⟶ latchingObject (n + 1) X := (limit.π F t).unop
  refine ⟨⟨s, ?_, TopCat.isTerminalPUnit.hom_ext _ _⟩⟩
  apply Quiver.Hom.op_inj
  refine limit.hom_ext (F := F) fun j ↦ ?_
  let g : j ⟶ t := ⟨(isTerminalZero.from _).op.op, Subtype.ext (isTerminalZero.hom_ext _ _)⟩
  have hg := limit.w F g
  have hF : F.map g = 𝟙 _ := Quiver.Hom.unop_inj (TopCat.isTerminalPUnit.hom_ext _ _)
  rw [hF, Category.comp_id] at hg
  have hj : (latchingMap (n + 1) X).op ≫ limit.π F j = 𝟙 _ :=
    Quiver.Hom.unop_inj (TopCat.isTerminalPUnit.hom_ext _ _)
  have key : limit.π F t ≫ (latchingMap (n + 1) X).op ≫ limit.π F j = limit.π F j := by
    rw [hj]; exact (Category.comp_id _).trans hg.symm
  exact (Category.assoc _ _ _).trans (key.trans (Category.id_comp _).symm)

/-- The constant simplicial space at a point is Reedy cofibrant: `L_0 = ∅ ⟶ *` is the generating
cofibration `|∂Δ[0]| ⟶ |Δ[0]|` up to isomorphism, and for `n ≥ 1` the latching map `L_n ⟶ *` is a
homeomorphism, the latching weight's category of elements having the terminal object
`[n] ⟶ [0]`. -/
theorem isReedyCofibrant_const_punit :
    ((SimplicialObject.const TopCat.{u}).obj (TopCat.of PUnit.{u + 1})).IsReedyCofibrant := by
  intro n
  cases n with
  | zero =>
    obtain ⟨hL⟩ := isInitial_latchingObject_zero
      ((SimplicialObject.const TopCat.{u}).obj (TopCat.of PUnit.{u + 1}))
    have h₀ : IsInitial (∂Δ[0] : SSet.{u}) := by
      rw [SSet.boundary_zero]; exact SSet.Subcomplex.isInitialBot
    let e : |Δ[0]| ≅ TopCat.of PUnit.{u + 1} := SSet.toTopSimplex.{u}.app ⦋0⦌ ≪≫
      TopCat.isoOfHomeo (Homeomorph.homeomorphOfUnique _ _)
    rw [show latchingMap 0 _ = (hL.uniqueUpToIso (h₀.isInitialObj SSet.toTop)).hom ≫
      SSet.toTop.map (∂Δ[0].ι) ≫ e.hom from TopCat.isTerminalPUnit.hom_ext _ _]
    exact MorphismProperty.comp_mem (TopCat.generatingCofibrations.{u}.rlp.llp) _ _
      (MorphismProperty.llp_of_isIso _ _)
      (MorphismProperty.comp_mem _ _ _ (boundary_mem_quillenCofibrations 0)
        (MorphismProperty.llp_of_isIso _ _))
  | succ n =>
    have := isIso_latchingMap_succ_const_punit.{u} n
    exact MorphismProperty.llp_of_isIso _ _

/-- The constant simplicial space at a point is degenerate in dimension `1` and above (for
`k ≥ 1` its one `k`-simplex is a degeneracy of its one `(k - 1)`-simplex). -/
theorem isDegenerateFrom_one_const_punit :
    ((SimplicialObject.const TopCat.{u}).obj (TopCat.of PUnit.{u + 1})).IsDegenerateFrom 1 := by
  intro k hk
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [SSet.degenerate_eq_iUnion_range_σ]
  exact Set.eq_univ_of_forall fun _ ↦ Set.mem_iUnion.2 ⟨0, PUnit.unit, rfl⟩

/-- In positive dimensions the predicate reads as printed: `X` is degenerate in dimension `q + 1`
and above iff for every `n ≥ q` every point of `X_{n+1}` lies in some `s_i(X_n)`. -/
theorem isDegenerateFrom_iff_mem_range_σ (X : SimplicialObject TopCat.{u}) (q : ℕ) :
    X.IsDegenerateFrom (q + 1) ↔
      ∀ n, q ≤ n → ∀ x : X _⦋n + 1⦌, ∃ (i : Fin (n + 1)) (y : X _⦋n⦌), X.σ i y = x := by
  constructor
  · intro h n hn x
    have hx : x ∈ SSet.degenerate
        (((SimplicialObject.whiskering _ _).obj (forget TopCat.{u})).obj X) (n + 1) :=
      (h (n + 1) (by omega)) ▸ trivial
    rw [SSet.degenerate_eq_iUnion_range_σ] at hx
    obtain ⟨i, y, hy⟩ := Set.mem_iUnion.1 hx
    exact ⟨i, y, hy⟩
  · intro h k hk
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    rw [SSet.degenerate_eq_iUnion_range_σ]
    refine Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.2 ?_
    obtain ⟨i, y, hy⟩ := h n (by omega) x
    exact ⟨i, y, hy⟩

/-- A continuous map from a preconnected space to `ℚ` is constant. -/
theorem eq_of_continuous_ulift_rat {Y : Type*} [TopologicalSpace Y] [PreconnectedSpace Y]
    (f : Y → ULift.{u} ℚ) (hf : Continuous f) (x y : Y) : f x = f y :=
  ULift.ext _ _ <| (isPreconnected_univ.image _ (continuous_uliftDown.comp hf).continuousOn
    ).subsingleton ⟨x, trivial, rfl⟩ ⟨y, trivial, rfl⟩

/-- `∅ ⟶ ℚ` (usual topology) is not a Quillen cofibration: `ℚ` is not cofibrant. The identity
`ℚ_disc ⟶ ℚ` has the right lifting property against every `|∂Δ[n]| ⟶ |Δ[n]|` (a map from the
connected `|Δ[n]|` to `ℚ` is constant, so it lifts to `ℚ_disc`), but `ℚ ⟶ ℚ` does not lift
through it. -/
theorem not_quillenCofibrations_rat :
    ¬ TopCat.quillenCofibrations (TopCat.isInitialPEmpty.{u}.to (TopCat.of (ULift.{u} ℚ))) := by
  intro h
  have : DiscreteTopology (WithTopology (ULift.{u} ℚ) ⊥) := ⟨rfl⟩
  let p : TopCat.of (WithTopology (ULift.{u} ℚ) ⊥) ⟶ TopCat.of (ULift.{u} ℚ) :=
    TopCat.ofHom ⟨WithTopology.ofTopology, continuous_of_discreteTopology⟩
  have hp : TopCat.generatingCofibrations.rlp p := by
    rintro _ _ _ ⟨n⟩
    refine ⟨fun {a b} sq ↦ ⟨⟨⟨TopCat.ofHom ⟨fun x ↦ WithTopology.toTopology ⊥ (b x), ?_⟩,
      ?_, rfl⟩⟩⟩⟩
    · refine continuous_of_const fun x y ↦ ?_
      let e := TopCat.homeoOfIso (SSet.toTopSimplex.{u}.app ⦋n⦌).symm
      obtain ⟨x, rfl⟩ := e.surjective x
      obtain ⟨y, rfl⟩ := e.surjective y
      exact congrArg _ <|
        eq_of_continuous_ulift_rat (b ∘ e) (b.hom.continuous.comp e.continuous) x y
    · ext x
      exact congrArg ULift.down (ConcreteCategory.congr_hom sq.w x).symm
  have := h _ hp
  have sq : CommSq (TopCat.isInitialPEmpty.to _) (TopCat.isInitialPEmpty.to _) p (𝟙 _) :=
    ⟨TopCat.isInitialPEmpty.hom_ext _ _⟩
  have hl : ∀ x, WithTopology.ofTopology (sq.lift x) = x :=
    ConcreteCategory.congr_hom sq.fac_right
  have hc := (isOpen_discrete {WithTopology.toTopology ⊥ (ULift.up.{u} (0 : ℚ))}).preimage
    sq.lift.hom.continuous
  have hs : (⇑sq.lift ⁻¹' {WithTopology.toTopology ⊥ (ULift.up.{u} (0 : ℚ))}) =
      ({ULift.up 0} : Set (ULift.{u} ℚ)) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    refine ⟨fun hx ↦ by rw [← hl x, hx], fun hx ↦ ?_⟩
    rw [← WithTopology.toTopology_ofTopology ⊥ (sq.lift x), hl, hx]
  rw [hs] at hc
  have := Homeomorph.ulift.{u}.isOpenMap _ hc
  rw [Set.image_singleton] at this
  exact not_isOpen_singleton (0 : ℚ) this

/-- The constant simplicial space at `ℚ` (usual topology) is not Reedy cofibrant: its `0`-th
latching map is `∅ ⟶ ℚ`. Catches a Reedy cofibrancy asking only that the latching maps be closed
embeddings (or injective), which the constant `ℚ` satisfies. -/
theorem not_isReedyCofibrant_const_rat :
    ¬ ((SimplicialObject.const TopCat.{u}).obj (TopCat.of (ULift.{u} ℚ))).IsReedyCofibrant :=
  fun h ↦ not_quillenCofibrations_rat.{u} (quillenCofibrations_of_isReedyCofibrant _ h)

/-- In the Sierpiński space `Prop`, `p` specializes to `q` when `q` implies `p`. -/
theorem specializes_of_imp {p q : Prop} (h : q → p) : p ⤳ q := by
  by_cases hq : q
  · rw [eq_true hq, eq_true (h hq)]
  · rw [eq_false hq, Specializes, nhds_false]
    exact le_top

/-- If every point of `X_k` is degenerate and the latching map `L_k X ⟶ X_k` is an
isomorphism, then a set `U ⊆ X_k` is open as soon as all its preimages under `f^*`, `f` not
mono, are open. -/
theorem isOpen_of_isIso_latchingMap (X : SimplicialObject TopCat.{u}) (k : ℕ)
    (hX : SSet.degenerate (((SimplicialObject.whiskering _ _).obj (forget TopCat.{u})).obj X) k =
      Set.univ)
    [IsIso (latchingMap k X)] (U : Set (X _⦋k⦌))
    (hU : ∀ (j : SimplexCategory) (f : ⦋k⦌ ⟶ j), ¬ Mono f → IsOpen (X.map f.op ⁻¹' U)) :
    IsOpen U := by
  let W := latchingWeight k
  let T := TopCat.of (ULift.{u} Prop)
  let g : ∀ ⦃j : SimplexCategoryᵒᵖᵒᵖ⦄ (_ : W.obj j), X.obj j.unop ⟶ T := fun j x ↦
    TopCat.ofHom ⟨fun y ↦ ULift.up (X.map x.1.op y ∈ U),
      continuous_uliftUp.comp (continuous_Prop.2 (hU _ x.1 x.2))⟩
  let d : latchingObject k X ⟶ T :=
    ((W.isLimitWeightedLimCone X.op).lift (Z := op T) (fun j x ↦ (g x).op)
      (fun j₁ j₂ x f ↦ by
        apply Quiver.Hom.unop_inj
        ext y
        change X.map x.1.op (X.map f.unop y) ∈ U ↔ X.map (x.1 ≫ f.unop.unop).op y ∈ U
        rw [op_comp, X.map_comp]
        rfl)).unop
  have key : ∀ y, (inv (latchingMap k X) ≫ d) y = ULift.up (y ∈ U) := by
    intro y
    have hy : y ∈ SSet.degenerate
        (((SimplicialObject.whiskering _ _).obj (forget TopCat.{u})).obj X) k := hX ▸ trivial
    obtain ⟨m, hm, f, z, rfl⟩ := hy
    have hf : ¬ Mono f := fun h ↦ by
      have := SimplexCategory.le_of_mono f
      omega
    let x : W.obj (op (op ⦋m⦌)) := ⟨f, hf⟩
    let ι : X _⦋m⦌ ⟶ latchingObject k X := (W.weightedLimObjObjπ X.op x).unop
    have hA : ι ≫ latchingMap k X = X.map f.op := by
      apply Quiver.Hom.op_inj
      rw [op_comp]
      exact Functor.isLimitWeightedLimCone_fac _ _ _ _ x
    have hB : ι ≫ d = g x := by
      apply Quiver.Hom.op_inj
      rw [op_comp]
      exact Functor.isLimitWeightedLimCone_fac _ _ _ _ x
    have h1 : inv (latchingMap k X) (X.map f.op z) = ι z := by
      rw [← hA]
      exact ConcreteCategory.congr_hom (IsIso.hom_inv_id (latchingMap k X)) (ι z)
    change d (inv (latchingMap k X) (X.map f.op z)) = _
    rw [h1]
    exact ConcreteCategory.congr_hom hB z
  have hc := (inv (latchingMap k X) ≫ d).hom.continuous
  have := (isOpen_singleton_true.preimage continuous_uliftDown).preimage hc
  convert this using 1
  ext y
  rw [Set.mem_preimage, Set.mem_preimage, Set.mem_singleton_iff]
  erw [key]
  exact ⟨fun h ↦ eq_true h, of_eq_true⟩

/-- The degeneracy is the printed one, not the colimit latching map's: the simplicial space `X`
with `X_m` the monotone maps `[m] → {0 < 1}` in the subspace topology of the Sierpiński power
`Prop^{m+1}` (`{True}` open; precomposition as structure maps) has every `k`-simplex, `k ≥ 2`,
degenerate, yet its latching map `L_2 X ⟶ X_2` is not a homeomorphism: `U = {001, 111}` is not
open in `X_2`, while every preimage `(f^*)⁻¹ U`, `f : [2] → [m]` not mono, is open. -/
theorem exists_isDegenerateFrom_two_not_isIso_latchingMap :
    ∃ X : SimplicialObject TopCat.{0}, X.IsDegenerateFrom 2 ∧ ¬ IsIso (latchingMap 2 X) := by
  classical
  let X : SimplicialObject TopCat.{0} :=
    { obj m := TopCat.of {g : Fin (m.unop.len + 1) → Prop // Monotone g}
      map f := TopCat.ofHom ⟨fun g ↦ ⟨g.1 ∘ f.unop.toOrderHom, g.2.comp f.unop.toOrderHom.monotone⟩,
        by
          refine Continuous.subtype_mk ?_ _
          exact continuous_pi fun i ↦ (continuous_apply _).comp continuous_subtype_val⟩
      map_id _ := rfl
      map_comp _ _ := rfl }
  have hdeg : X.IsDegenerateFrom 2 := by
    refine fun k hk ↦ Set.eq_univ_of_forall fun (x : {g : Fin (k + 1) → Prop // Monotone g}) ↦ ?_
    refine ⟨1, by omega, SimplexCategory.mkHom ⟨fun j ↦ if x.1 j then 1 else 0, fun a b hab ↦ ?_⟩,
      ⟨fun i : Fin 2 ↦ i = 1, fun a b hab h ↦ ?_⟩, ?_⟩
    · change (if x.1 a then (1 : Fin 2) else 0) ≤ (if x.1 b then 1 else 0)
      by_cases ha : x.1 a
      · rw [if_pos ha, if_pos (x.2 hab ha)]
      · rw [if_neg ha]
        exact Fin.zero_le _
    · subst h
      exact le_antisymm (Fin.le_last b) hab
    · apply Subtype.ext
      funext j
      change ((if x.1 j then (1 : Fin 2) else 0) = 1) = x.1 j
      by_cases hj : x.1 j
      · rw [if_pos hj, eq_self, eq_true hj]
      · rw [if_neg hj]
        exact propext ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h hj⟩
  refine ⟨X, hdeg, fun h ↦ ?_⟩
  let U : Set {g : Fin 3 → Prop // Monotone g} := {g | g.1 2 ∧ (g.1 0 ↔ g.1 1)}
  have hU : IsOpen U := by
    refine isOpen_of_isIso_latchingMap X 2 (hdeg 2 le_rfl) U fun j f hf ↦ ?_
    let φ := f.toOrderHom
    have hφ : φ 0 = φ 1 ∨ φ 1 = φ 2 := by
      by_contra hne
      rw [not_or] at hne
      apply hf
      rw [SimplexCategory.mono_iff_injective]
      refine StrictMono.injective (Fin.strictMono_iff_lt_succ.2 fun i ↦ ?_)
      fin_cases i
      · exact lt_of_le_of_ne (φ.monotone (by decide)) hne.1
      · exact lt_of_le_of_ne (φ.monotone (by decide)) hne.2
    have hc : ∀ i, Continuous fun g : X.obj (op j) ↦
        (g : {g : Fin (j.len + 1) → Prop // Monotone g}).1 i :=
      fun i ↦ (continuous_apply i).comp continuous_subtype_val
    rcases hφ with h01 | h12
    · convert continuous_Prop.1 (hc (φ 2)) using 1
      ext g
      change (g.1 (φ 2) ∧ (g.1 (φ 0) ↔ g.1 (φ 1))) ↔ g.1 (φ 2)
      rw [h01]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, Iff.rfl⟩⟩
    · convert (continuous_Prop.1 (hc (φ 0))).inter (continuous_Prop.1 (hc (φ 2))) using 1
      ext g
      change (g.1 (φ 2) ∧ (g.1 (φ 0) ↔ g.1 (φ 1))) ↔ g.1 (φ 0) ∧ g.1 (φ 2)
      rw [h12]
      exact ⟨fun h ↦ ⟨h.2.2 h.1, h.1⟩, fun h ↦ ⟨h.2, iff_of_true h.1 h.2⟩⟩
  let a : {g : Fin 3 → Prop // Monotone g} := ⟨fun i ↦ 1 ≤ i, fun _ _ hab h ↦ h.trans hab⟩
  let b : {g : Fin 3 → Prop // Monotone g} := ⟨fun i ↦ 2 ≤ i, fun _ _ hab h ↦ h.trans hab⟩
  have hab : a ⤳ b := (subtype_specializes_iff a b).2 (specializes_pi.2 fun i ↦
    specializes_of_imp (fun h ↦ (show (1 : Fin 3) ≤ 2 by decide).trans h))
  have hb : b ∈ U := show (2 : Fin 3) ≤ 2 ∧ ((2 : Fin 3) ≤ 0 ↔ (2 : Fin 3) ≤ 1) by decide
  have ha : a ∉ U := show ¬ ((1 : Fin 3) ≤ 2 ∧ ((1 : Fin 3) ≤ 0 ↔ (1 : Fin 3) ≤ 1)) by decide
  exact ha (hab.mem_open hU hb)

/-! ### The realization bifunctor on points -/

/-- The value of the realization bifunctor at `(m, n)` is the product `X_m × Δ^{i n}`. -/
theorem realizationBifunctor_obj_obj_obj {J : Type} [SmallCategory J] (i : J ⥤ SimplexCategory)
    (X : Jᵒᵖ ⥤ TopCat.{u}) (m n : J) :
    (((realizationBifunctor i).obj X).obj (op m)).obj n =
      X.obj (op m) ⊗ toTop.{u}.obj (i.obj n) :=
  rfl

/-- In its first variable the realization bifunctor sends `θ : m ⟶ m'` to
`(x, u) ↦ (θ^* x, u)`. -/
theorem realizationBifunctor_obj_map_app_apply {J : Type} [SmallCategory J]
    (i : J ⥤ SimplexCategory) (X : Jᵒᵖ ⥤ TopCat.{u}) {m m' : J} (θ : m ⟶ m') (n : J)
    (p : (X.obj (op m') ⊗ toTop.{u}.obj (i.obj n) : TopCat.{u})) :
    (((realizationBifunctor i).obj X).map θ.op).app n p = (X.map θ.op p.1, p.2) :=
  rfl

/-- In its second variable the realization bifunctor sends `θ : n ⟶ n'` to
`(x, u) ↦ (x, θ_* u)`. -/
theorem realizationBifunctor_obj_obj_map_apply {J : Type} [SmallCategory J]
    (i : J ⥤ SimplexCategory) (X : Jᵒᵖ ⥤ TopCat.{u}) (m : J) {n n' : J} (θ : n ⟶ n')
    (p : (X.obj (op m) ⊗ toTop.{u}.obj (i.obj n) : TopCat.{u})) :
    (((realizationBifunctor i).obj X).obj (op m)).map θ p =
      (p.1, toTop.{u}.map (i.map θ) p.2) :=
  rfl

/-- A map `φ` of simplicial spaces acts on the realization bifunctor by `(x, u) ↦ (φ x, u)`. -/
theorem realizationBifunctor_map_app_app_apply {J : Type} [SmallCategory J]
    (i : J ⥤ SimplexCategory) {X Y : Jᵒᵖ ⥤ TopCat.{u}} (φ : X ⟶ Y) (m n : J)
    (p : (X.obj (op m) ⊗ toTop.{u}.obj (i.obj n) : TopCat.{u})) :
    (((realizationBifunctor i).map φ).app (op m)).app n p = (φ.app (op m) p.1, p.2) :=
  rfl

/-! ### Classes of points of the realization -/

/-- The realization of a map `φ` of simplicial spaces sends the class `|x, u|` to
`|φ x, u|`. -/
theorem geometricRealization_map_ι_apply {X Y : SimplicialObject TopCat.{u}} (φ : X ⟶ Y)
    (q : SimplexCategory) (p : (X.obj (op q) ⊗ toTop.{u}.obj q : TopCat.{u})) :
    geometricRealization.map φ (coend.ι ((realizationBifunctor (𝟭 SimplexCategory)).obj X) q p) =
      coend.ι ((realizationBifunctor (𝟭 SimplexCategory)).obj Y) q (φ.app (op q) p.1, p.2) :=
  ConcreteCategory.congr_hom
    (coend.ι_map ((realizationBifunctor (𝟭 SimplexCategory)).map φ) q) p

/-- The identifications of the realization: for `θ : [m] ⟶ [n]`, `x ∈ X_n` and `u ∈ Δ^m` the
classes `|θ^* x, u|` and `|x, θ_* u|` agree. -/
theorem geometricRealization_ι_condition (X : SimplicialObject TopCat.{u})
    {m n : SimplexCategory} (θ : m ⟶ n) (x : X.obj (op n)) (v : toTop.{u}.obj m) :
    (coend.ι ((realizationBifunctor (𝟭 SimplexCategory)).obj X) m (X.map θ.op x, v) :
        geometricRealization.obj X) =
      coend.ι ((realizationBifunctor (𝟭 SimplexCategory)).obj X) n (x, toTop.{u}.map θ v) :=
  ConcreteCategory.congr_hom
    (coend.condition ((realizationBifunctor (𝟭 SimplexCategory)).obj X) θ) (x, v)

/-- Every point of the realization `|X|` is a class `|x, u|` with `x ∈ X_q` and `u ∈ Δ^q`. -/
theorem exists_geometricRealization_ι_eq (X : SimplicialObject TopCat.{u})
    (p : geometricRealization.obj X) :
    ∃ (q : SimplexCategory) (x : X.obj (op q)) (v : toTop.{u}.obj q),
      coend.ι ((realizationBifunctor (𝟭 SimplexCategory)).obj X) q (x, v) = p := by
  obtain ⟨q, y, hy⟩ :=
    TopCat.exists_coend_ι_eq ((realizationBifunctor (𝟭 SimplexCategory)).obj X) p
  exact ⟨q, y.1, y.2, hy⟩

/-- Two classes `|x, u|` and `|y, v|` of the realization agree exactly when the pairs are
related by the equivalence relation generated by `(θ^* x, u) ~ (x, θ_* u)`: the underlying set
of `|X|` is the quotient of the disjoint union of the `X_q × Δ^q` by that relation. -/
theorem geometricRealization_ι_eq_iff (X : SimplicialObject TopCat.{u})
    (a b : Σ q : SimplexCategory, X.obj (op q) × toTop.{u}.obj q) :
    (coend.ι ((realizationBifunctor (𝟭 SimplexCategory)).obj X) a.1 a.2 :
        geometricRealization.obj X) =
      coend.ι ((realizationBifunctor (𝟭 SimplexCategory)).obj X) b.1 b.2 ↔
    Relation.EqvGen (fun a b : Σ q : SimplexCategory, X.obj (op q) × toTop.{u}.obj q =>
      ∃ (θ : a.1 ⟶ b.1) (x : X.obj (op b.1)) (v : toTop.{u}.obj a.1),
        a.2 = (X.map θ.op x, v) ∧ b.2 = (x, toTop.{u}.map θ v)) a b := by
  refine (TopCat.coend_ι_eq_iff ((realizationBifunctor (𝟭 SimplexCategory)).obj X) a b).trans ?_
  refine Iff.of_eq (congrFun (congrFun (congrArg Relation.EqvGen ?_) a) b)
  funext c d
  refine propext ⟨?_, ?_⟩
  · rintro ⟨θ, y, h1, h2⟩
    exact ⟨θ, y.1, y.2, h1.symm, h2.symm⟩
  · rintro ⟨θ, x, v, h1, h2⟩
    exact ⟨θ, (x, v), h1.symm, h2.symm⟩

/-- The topology of the realization is the quotient topology of the disjoint union of the
`X_q × Δ^q`: a subset of `|X|` is closed exactly when its preimage in every `X_q × Δ^q` is
closed. -/
theorem geometricRealization_isClosed_iff (X : SimplicialObject TopCat.{u})
    (Z : Set (geometricRealization.obj X)) :
    IsClosed Z ↔ ∀ q : SimplexCategory,
      IsClosed (coend.ι ((realizationBifunctor (𝟭 SimplexCategory)).obj X) q ⁻¹' Z) :=
  TopCat.isClosed_coend_iff ((realizationBifunctor (𝟭 SimplexCategory)).obj X) Z

/-- The topology of the realization is the final topology for the class maps
`X_q × Δ^q ⟶ |X|`. -/
theorem geometricRealization_topology (X : SimplicialObject TopCat.{u}) :
    (geometricRealization.obj X).str = ⨆ q : SimplexCategory,
      (X.obj (op q) ⊗ toTop.{u}.obj q : TopCat.{u}).str.coinduced
        (coend.ι ((realizationBifunctor (𝟭 SimplexCategory)).obj X) q) :=
  TopCat.coend_topology ((realizationBifunctor (𝟭 SimplexCategory)).obj X)

/-- The topology of the realization is the union topology of the skeletal filtration: with
`F_q|X|` the image of the `X_i × Δ^i`, `i ≤ q`, in its quotient topology, a subset `Z` of `|X|`
is closed exactly when every `Z ∩ F_q|X|` is closed in `F_q|X|`, that is when the preimage of
`Z` in `X_i × Δ^i` is closed for all `i ≤ q` and all `q`. -/
theorem geometricRealization_isClosed_iff_forall_le (X : SimplicialObject TopCat.{u})
    (Z : Set (geometricRealization.obj X)) :
    IsClosed Z ↔ ∀ q i : ℕ, i ≤ q →
      IsClosed (coend.ι ((realizationBifunctor (𝟭 SimplexCategory)).obj X) ⦋i⦌ ⁻¹' Z) := by
  rw [geometricRealization_isClosed_iff]
  constructor
  · intro h q i _
    exact h ⦋i⦌
  · intro h q
    exact h q.len q.len le_rfl

/-! ### Constant simplicial spaces -/

/-- The realization of the constant simplicial space at any space `X` is `X`: there is a
homeomorphism `|const X| ≅ X` sending every class `|x, u|` to `x`. -/
theorem exists_geometricRealization_const_iso (X : TopCat.{u}) :
    ∃ e : geometricRealization.obj ((SimplicialObject.const TopCat.{u}).obj X) ≅ X,
      ∀ (q : SimplexCategory) (p : (X ⊗ toTop.{u}.obj q : TopCat.{u})),
        e.hom (coend.ι ((realizationBifunctor (𝟭 SimplexCategory)).obj
          ((SimplicialObject.const TopCat.{u}).obj X)) q p) = p.1 := by
  let F := (realizationBifunctor (𝟭 SimplexCategory)).obj
    ((SimplicialObject.const TopCat.{u}).obj X)
  let r : coend F ⟶ X := coend.desc (F := F)
    (fun a ↦ CartesianMonoidalCategory.fst X (toTop.{u}.obj a))
    (fun _ _ _ ↦ by ext p; rfl)
  let s : X ⟶ coend F := CartesianMonoidalCategory.lift (𝟙 X)
    (TopCat.ofHom (ContinuousMap.const X (default : toTop.{u}.obj ⦋0⦌))) ≫ coend.ι F ⦋0⦌
  have hr : ∀ (q : SimplexCategory) (p : (X ⊗ toTop.{u}.obj q : TopCat.{u})),
      r (coend.ι F q p) = p.1 := fun q p ↦
    ConcreteCategory.congr_hom (coend.ι_desc (F := F) _ _ q) p
  refine ⟨{ hom := r, inv := s, hom_inv_id := ?_, inv_hom_id := ?_ }, hr⟩
  · refine coend.hom_ext fun j ↦ ?_
    ext p
    have h := ConcreteCategory.congr_hom (coend.condition F (isTerminalZero.from j)) p
    change coend.ι F ⦋0⦌ ((r (coend.ι F j p)), (default : toTop.{u}.obj ⦋0⦌)) = coend.ι F j p
    have e1 : ((r (coend.ι F j p), (default : toTop.{u}.obj ⦋0⦌)) :
        (X ⊗ toTop.{u}.obj ⦋0⦌ : TopCat.{u})) =
        (p.1, toTop.{u}.map (isTerminalZero.from j) p.2) :=
      Prod.ext (hr j p) (Subsingleton.elim (α := toTop.{u}.obj ⦋0⦌) _ _)
    exact (congrArg (fun y ↦ coend.ι F ⦋0⦌ y) e1).trans h.symm
  · ext x
    exact hr ⦋0⦌ (x, (default : toTop.{u}.obj ⦋0⦌))

/-- The realization of a constant simplicial space at a space with two distinct points has two
distinct points: the realization is not a point in general. -/
theorem geometricRealization_const_nontrivial (X : TopCat.{u}) [Nontrivial X] :
    Nontrivial (geometricRealization.obj ((SimplicialObject.const TopCat.{u}).obj X)) := by
  obtain ⟨e, -⟩ := exists_geometricRealization_const_iso X
  exact (TopCat.homeoOfIso e).toEquiv.nontrivial

/-- The homeomorphisms `|const X| ≅ X` are natural in `X`: on constant simplicial spaces the
realization functor is isomorphic to the identity functor of spaces. -/
theorem nonempty_const_comp_geometricRealization_iso :
    Nonempty (SimplicialObject.const TopCat.{u} ⋙ geometricRealization ≅ 𝟭 TopCat.{u}) := by
  choose e he using exists_geometricRealization_const_iso.{u}
  refine ⟨NatIso.ofComponents e fun {X Y} g ↦ ?_⟩
  refine coend.hom_ext fun q ↦ ?_
  ext p
  have h1 := geometricRealization_map_ι_apply ((SimplicialObject.const TopCat.{u}).map g) q p
  have h2 := he Y q (g p.1, p.2)
  have h3 := he X q p
  change (e Y).hom (geometricRealization.map ((SimplicialObject.const TopCat.{u}).map g)
    (coend.ι ((realizationBifunctor (𝟭 SimplexCategory)).obj
      ((SimplicialObject.const TopCat.{u}).obj X)) q p)) =
    g ((e X).hom (coend.ι ((realizationBifunctor (𝟭 SimplexCategory)).obj
      ((SimplicialObject.const TopCat.{u}).obj X)) q p))
  rw [h1, h3]
  exact h2

/-! ### The standard simplices -/

/-- The realization of the standard `n`-simplex, as a discrete simplicial space, is the
topological `n`-simplex: there is a homeomorphism `|Δ[n]| ≅ Δ^n` sending the class `|s, v|` of
a simplex `s : [m] ⟶ [n]` and a point `v ∈ Δ^m` to `s_* v`. -/
theorem exists_geometricRealization_stdSimplex_iso (n : ℕ) :
    ∃ e : geometricRealization.obj
        (((SimplicialObject.whiskering (Type u) TopCat.{u}).obj TopCat.discrete).obj Δ[n]) ≅
          toTop.{u}.obj ⦋n⦌,
      ∀ (m : SimplexCategory) (s : (Δ[n] : SSet.{u}).obj (op m)) (v : toTop.{u}.obj m),
        e.hom (coend.ι ((realizationBifunctor (𝟭 SimplexCategory)).obj
          (((SimplicialObject.whiskering (Type u) TopCat.{u}).obj TopCat.discrete).obj Δ[n]))
            m (s, v)) = toTop.{u}.map (SSet.stdSimplex.objEquiv s) v := by
  let D : SimplicialObject TopCat.{u} :=
    ((SimplicialObject.whiskering (Type u) TopCat.{u}).obj TopCat.discrete).obj Δ[n]
  let F := (realizationBifunctor (𝟭 SimplexCategory)).obj D
  have hD : ∀ m : SimplexCategory,
      DiscreteTopology (TopCat.discrete.obj ((Δ[n] : SSet.{u}).obj (op m))) := fun m ↦ ⟨rfl⟩
  let g : ∀ m : SimplexCategory, (F.obj (op m)).obj m ⟶ toTop.{u}.obj ⦋n⦌ := fun m ↦
    TopCat.ofHom ⟨fun p : (TopCat.discrete.obj ((Δ[n] : SSet.{u}).obj (op m))) × toTop.{u}.obj m ↦
        toTop.{u}.map (SSet.stdSimplex.objEquiv p.1) p.2,
      (@continuous_prod_of_discrete_left _ _ _ _ _ _ (hD m) _).2 fun t ↦
        (toTop.{u}.map (SSet.stdSimplex.objEquiv t)).hom.continuous⟩
  let r : coend F ⟶ toTop.{u}.obj ⦋n⦌ := coend.desc (F := F) g (fun i j f ↦ by
    ext p
    have h1 : SSet.stdSimplex.objEquiv ((Δ[n] : SSet.{u}).map f.op p.1) =
        f ≫ SSet.stdSimplex.objEquiv p.1 := rfl
    exact ConcreteCategory.congr_hom ((congrArg (fun θ ↦ toTop.{u}.map θ) h1).trans
      (toTop.{u}.map_comp f _)) p.2)
  let x0 : TopCat.discrete.obj ((Δ[n] : SSet.{u}).obj (op ⦋n⦌)) :=
    (SSet.stdSimplex.objEquiv (n := ⦋n⦌) (m := op ⦋n⦌)).symm (𝟙 _)
  let s : toTop.{u}.obj ⦋n⦌ ⟶ coend F :=
    CartesianMonoidalCategory.lift (TopCat.ofHom (ContinuousMap.const _ x0)) (𝟙 _) ≫
      coend.ι F ⦋n⦌
  have hr : ∀ (m : SimplexCategory) (t : (Δ[n] : SSet.{u}).obj (op m)) (v : toTop.{u}.obj m),
      r (coend.ι F m (t, v)) = toTop.{u}.map (SSet.stdSimplex.objEquiv t) v := fun m t v ↦
    ConcreteCategory.congr_hom (coend.ι_desc (F := F) g _ m) (t, v)
  refine ⟨{ hom := r, inv := s, hom_inv_id := ?_, inv_hom_id := ?_ }, hr⟩
  · refine coend.hom_ext fun m ↦ ?_
    ext p
    obtain ⟨t, v⟩ := p
    have h := ConcreteCategory.congr_hom (coend.condition F (SSet.stdSimplex.objEquiv t)) (x0, v)
    change coend.ι F ⦋n⦌ (x0, r (coend.ι F m (t, v))) = coend.ι F m (t, v)
    have e1 : ((x0, r (coend.ι F m (t, v))) :
        (TopCat.discrete.obj ((Δ[n] : SSet.{u}).obj (op ⦋n⦌)) ⊗ toTop.{u}.obj ⦋n⦌ : TopCat.{u})) =
        (x0, toTop.{u}.map (SSet.stdSimplex.objEquiv t) v) :=
      Prod.ext rfl (hr m t v)
    have e2 : (((Δ[n] : SSet.{u}).map (SSet.stdSimplex.objEquiv t).op x0, v) :
        (TopCat.discrete.obj ((Δ[n] : SSet.{u}).obj (op m)) ⊗ toTop.{u}.obj m : TopCat.{u})) =
        (t, v) :=
      Prod.ext ((congrArg (SSet.stdSimplex.objEquiv (n := ⦋n⦌) (m := op m)).symm
        (Category.comp_id (SSet.stdSimplex.objEquiv t))).trans (Equiv.symm_apply_apply _ t)) rfl
    exact (congrArg (fun y ↦ coend.ι F ⦋n⦌ y) e1).trans
      (h.symm.trans (congrArg (fun y ↦ coend.ι F m y) e2))
  · ext v
    change r (coend.ι F ⦋n⦌ (x0, v)) = v
    have h2 : SSet.stdSimplex.objEquiv x0 = 𝟙 (⦋n⦌ : SimplexCategory) := rfl
    exact (hr ⦋n⦌ x0 v).trans (ConcreteCategory.congr_hom
      ((congrArg (fun θ ↦ toTop.{u}.map θ) h2).trans (toTop.{u}.map_id _)) v)

/-- The realization of the standard `n`-simplex is path connected, as the topological
`n`-simplex is. -/
theorem pathConnectedSpace_geometricRealization_stdSimplex (n : ℕ) :
    PathConnectedSpace (geometricRealization.obj
      (((SimplicialObject.whiskering (Type u) TopCat.{u}).obj TopCat.discrete).obj Δ[n])) := by
  obtain ⟨e, -⟩ := exists_geometricRealization_stdSimplex_iso.{u} n
  exact (TopCat.homeoOfIso e).symm.surjective.pathConnectedSpace
    (TopCat.homeoOfIso e).symm.continuous

/-- The realization of the standard `1`-simplex is not a point: like the topological
`1`-simplex it has two distinct points. -/
theorem nontrivial_geometricRealization_stdSimplex_one :
    Nontrivial (geometricRealization.obj
      (((SimplicialObject.whiskering (Type u) TopCat.{u}).obj TopCat.discrete).obj Δ[1])) := by
  obtain ⟨e, -⟩ := exists_geometricRealization_stdSimplex_iso.{u} 1
  have h : Nontrivial (toTop.{u}.obj ⦋1⦌) :=
    ⟨⟨ULift.up (stdSimplex.vertex (0 : Fin 2)), ULift.up (stdSimplex.vertex (1 : Fin 2)),
      fun h ↦ absurd (stdSimplex.vertex_injective (S := ℝ) (congrArg ULift.down h))
        (by decide)⟩⟩
  exact (TopCat.homeoOfIso e).toEquiv.nontrivial

/-! ### Compactly generated spaces -/

/-- The source forms the products `X_q × Δ^q` among compactly generated spaces. For a compactly
generated space `Y` the plain product `Y × Δ^q` is compactly generated already, the simplex being
compact Hausdorff, so it is that product. -/
theorem compactlyGeneratedSpace_tensor_toTop (Y : TopCat.{u}) [CompactlyGeneratedSpace Y]
    (q : SimplexCategory) : CompactlyGeneratedSpace (Y ⊗ toTop.{u}.obj q : TopCat.{u}) := by
  have h1 : LocallyCompactSpace (toTop.{u}.obj q) :=
    inferInstanceAs (LocallyCompactSpace (ULift.{u} (stdSimplex ℝ (Fin (q.len + 1)))))
  have h2 : T2Space (toTop.{u}.obj q) :=
    inferInstanceAs (T2Space (ULift.{u} (stdSimplex ℝ (Fin (q.len + 1)))))
  exact PrincipalBundle.compactlyGeneratedSpace_prod_of_locallyCompactSpace
    (X := Y) (Y := toTop.{u}.obj q)

/-- The realization of a simplicial space whose levels are compactly generated is compactly
generated: it is a quotient of the disjoint union of the compactly generated spaces
`X_q × Δ^q`. -/
theorem compactlyGeneratedSpace_geometricRealization (X : SimplicialObject TopCat.{u})
    (hX : ∀ q : SimplexCategory, CompactlyGeneratedSpace (X.obj (op q))) :
    CompactlyGeneratedSpace (geometricRealization.obj X) := by
  have hW : ∀ q : SimplexCategory,
      CompactlyGeneratedSpace (X.obj (op q) ⊗ toTop.{u}.obj q : TopCat.{u}) := fun q ↦
    @compactlyGeneratedSpace_tensor_toTop (X.obj (op q)) (hX q) q
  refine compactlyGeneratedSpace_of_coinduced
    (X := Σ q : SimplexCategory, (X.obj (op q) ⊗ toTop.{u}.obj q : TopCat.{u}))
    (f := fun w ↦ coend.ι ((realizationBifunctor (𝟭 SimplexCategory)).obj X) w.1 w.2)
    (continuous_sigma fun q ↦
      (coend.ι ((realizationBifunctor (𝟭 SimplexCategory)).obj X) q).hom.continuous) ?_
  rw [geometricRealization_topology]
  change _ = TopologicalSpace.coinduced _ (⨆ q, TopologicalSpace.coinduced (Sigma.mk q) _)
  rw [coinduced_iSup]
  simp only [coinduced_compose]
  rfl

end CategoryTheory.SimplicialObject.Sanity

end
