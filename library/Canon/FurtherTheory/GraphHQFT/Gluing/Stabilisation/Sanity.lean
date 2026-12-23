import Canon.FurtherTheory.GraphHQFT.Gluing.Stabilisation
import Canon.Lemmas.FurtherTheory.GraphHQFT.DividedArc
import Canon.Lemmas.FurtherTheory.GraphHQFT.LineLoop
import Canon.Lemmas.FurtherTheory.GraphHQFT.Pieces

/-!
# Tests for the stabilisation of coloured `G`-graphs

* Every arc can be stabilised, with either side of the new coupon as its bottom base.  There is one
  arc and one coupon more, so no graph is its own stabilisation.
* The manifold and the base points are kept, and the maps are restricted.
* A detour has the same element, and the track of a piece the degree and the colour of the track of
  the arc.
* The bases of the new coupon carry the colour of the arc, or its dual, and the coupon has the
  identity.  The other coupons keep their morphisms.
* The round loop is coloured by a line, and its coupon by a scalar.  Its stabilisation has this
  scalar and the scalar `1`.
-/

namespace FurtherTheory.GraphHQFT.StabilisationSanity

open Set CategoryTheory MonoidalCategory TensorCat GGraph

universe w w' v' v u

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

section Graph

variable (P : ColouredXGraph S φ) {Γ' : RibbonGraph P.space} (J : P.graph.Insertion Γ')
  (h : Disjoint P.points Γ'.support)

/-- The stabilised graph has one arc and one coupon more. -/
theorem graph_stabilise : (P.stabilise J h).graph.arcs = P.graph.arcs + 1 ∧
    (P.stabilise J h).graph.coupons = P.graph.coupons + 1 :=
  ⟨J.arcs_eq, J.coupons_eq⟩

/-- **Example.**  Every arc can be stabilised, with either side of the new coupon as its bottom
base.  The arc on this base runs out of the coupon if `e` is `true`. -/
theorem exists_stabilise (r : Fin P.graph.arcs) (e : Bool) :
    ∃ (Γ' : RibbonGraph P.space) (J : P.graph.Insertion Γ') (h : Disjoint P.points Γ'.support),
      J.arc J.below.1 = r ∧ J.below.2 = e ∧ (P.stabilise J h).graph.arcs = P.graph.arcs + 1 := by
  obtain ⟨Γ', J, h, hr, he⟩ := P.exists_insertion r e
  exact ⟨Γ', J, h, hr, he, J.arcs_eq⟩

/-- **Non-example.**  No coloured graph is its own stabilisation. -/
theorem stabilise_ne : P.stabilise J h ≠ P := fun h' => by
  have h₁ := J.coupons_eq
  have h₂ : Γ'.coupons = P.graph.coupons := congrArg (fun P => P.graph.coupons) h'
  omega

/-- The manifold and the base points are kept. -/
theorem space_stabilise : (P.stabilise J h).space = P.space ∧ (P.stabilise J h).points = P.points :=
  ⟨rfl, rfl⟩

end Graph

variable {P : ColouredXGraph S φ} {Γ' : RibbonGraph P.space} {J : P.graph.Insertion Γ'}
  {h : Disjoint P.points Γ'.support}

/-- The maps in the homotopy class are restricted to the complement of the new graph. -/
theorem exists_rep (g : P.mapClass.Rep) :
    ∃ g' : (P.stabilise J h).mapClass.Rep, ∀ w, g'.1.1 w = g.1.1 (J.incl w) :=
  ⟨g.comap J.incl fun _ hp => hp, fun _ => rfl⟩

variable {p : (P.stabilise J h).Point}

/-- A detour has the same element in both graphs. -/
theorem elem_stabilise {q : (P.stabilise J h).Point} (β : (P.stabilise J h).Detour p q) :
    elem φ β = elem φ (p := oldPoint J h p) (q := oldPoint J h q) (β.map J.incl) :=
  (GGraph.elem_stabilise φ J h β).symm

variable (J h) in
/-- The track `ρ` of a stratum of the old graph runs along the path `γ` off the new graph and then
in the parallel copy of the stratum. -/
def Prolongs {w : ↥Γ'.supportᶜ} (γ : Path.Homotopic.Quotient p.1 w) {e : P.graph.Stratum}
    (ρ : P.Track (oldPoint J h p) e) : Prop :=
  ∃ δ : Path (J.incl w) (P.graph.copy e), (∀ s, ∃ c, δ s = P.graph.copyPoint e c) ∧
    ρ = (γ.map J.incl).trans (.mk δ)

theorem Prolongs.eq {w : ↥Γ'.supportᶜ} {γ : Path.Homotopic.Quotient p.1 w} {e : P.graph.Stratum}
    {ρ : P.Track (oldPoint J h p) e} (H : Prolongs J h γ ρ) {a : RibbonGraphB.unitSquare}
    (hw : J.incl w = P.graph.copyPoint e a) :
    ρ = ((γ.map J.incl).cast rfl hw.symm).trans
      (.mk (P.graph.copyPath e a RibbonGraph.centre)) := by
  obtain ⟨δ, hδ, rfl⟩ := H
  have key : ∀ {v v' : ↥P.graph.supportᶜ} (hv : v = v')
      (α : Path.Homotopic.Quotient (oldPoint J h p).1 v) (δ : Path v (P.graph.copy e))
      (κ : Path.Homotopic.Quotient v' (P.graph.copy e)),
      Path.Homotopic.Quotient.mk (δ.cast hv.symm rfl) = κ →
        α.trans (.mk δ) = (α.cast rfl hv.symm).trans κ := by
    rintro v _ rfl α δ _ rfl
    rw [Path.Homotopic.Quotient.cast_rfl_rfl]
    rfl
  refine key hw _ δ _ ?_
  obtain ⟨δ', h₁, h₂⟩ := RibbonGraph.exists_path_eq_copyPath (j := id) continuous_id
    Function.injective_id e (δ.cast hw.symm rfl) (fun s => (hδ s).imp fun _ h => congrArg _ h) rfl
      rfl
  rw [← h₁]
  exact congrArg _ (Path.ext (funext fun s => Subtype.ext (h₂ s)))

/-- Every track of a piece has such a track of the arc, and so have the tracks of coupons. -/
theorem exists_prolongs {w : ↥Γ'.supportᶜ} (γ : Path.Homotopic.Quotient p.1 w)
    {e : P.graph.Stratum} {a : RibbonGraphB.unitSquare} (hw : J.incl w = P.graph.copyPoint e a) :
    ∃ ρ, Prolongs J h γ (e := e) ρ :=
  ⟨_, (P.graph.copyPath e a RibbonGraph.centre).cast hw rfl, fun _ => ⟨_, rfl⟩, rfl⟩

/-- A track of a piece has the degree of the track of the arc. -/
theorem degree_stabilise {r : Fin Γ'.arcs} {γ : (P.stabilise J h).Track p (.inl r)}
    {ρ : P.Track (oldPoint J h p) (.inl (J.arc r))} (H : Prolongs J h γ ρ) :
    degree φ γ = degree φ ρ := by
  rw [H.eq (J.incl_copy r)]
  exact (degree_arcTrack φ J h γ).symm

/-- **The colours.**  A track of a piece has the colour of the track of the arc. -/
theorem colour_stabilise {r : Fin Γ'.arcs} {γ : (P.stabilise J h).Track p (.inl r)}
    {ρ : P.Track (oldPoint J h p) (.inl (J.arc r))} (H : Prolongs J h γ ρ) :
    (P.stabilise J h).colouring.colour γ = P.colouring.colour ρ :=
  congrArg P.colouring.colour (H.eq (J.incl_copy r)).symm

/-- **The new coupon** has the identity. -/
theorem hom_new (γ : (P.stabilise J h).Track p (.inr (J.coupon none))) :
    HEq ((P.stabilise J h).colouring.hom γ) (𝟙 ((P.stabilise J h).colouring.base γ false)) :=
  (heq_of_eq (P.colouring.stabiliseHom_none J h γ)).trans (eqToHom_heq_id_dom _ _ _)

/-- Each base of the new coupon has the colour of the arc, or its dual if the arc on the bottom base
runs into the coupon. -/
theorem base_new {γ : (P.stabilise J h).Track p (.inr (J.coupon none))}
    {ρ : P.Track (oldPoint J h p) (.inl (J.arc J.below.1))} (H : Prolongs J h γ ρ) (top : Bool) :
    Nonempty ((P.stabilise J h).colouring.base γ top ≅
      if J.below.2 then P.colouring.colour ρ else ((P.colouring.colour ρ)ᘁ : C)) := by
  have key : ∀ {n : ℕ} (_ : n = 1) {f : Fin n → C} {Z : C} (_ : ∀ i, f i = Z),
      Nonempty (tensorObj f ≅ Z) := by
    rintro _ rfl f Z hf
    exact ⟨ρ_ _ ≪≫ eqToIso (hf 0)⟩
  have hs : ∀ (e : Bool) (Z : C), signed e Z = if e then Z else (Zᘁ : C) := fun e Z => by
    cases e <;> rfl
  rw [← hs]
  refine key (length_new J top) fun i => ?_
  rw [H.eq J.incl_new]
  exact P.colouring.signed_colour_congr (get_new J top i).1 (arcTrack_new J h γ top i)
    (get_new J top i).2

/-- The other coupons keep their morphisms. -/
theorem hom_old {c : Fin P.graph.coupons} {γ : (P.stabilise J h).Track p (.inr (J.coupon (some c)))}
    {ρ : P.Track (oldPoint J h p) (.inr c)} (H : Prolongs J h γ ρ) :
    HEq ((P.stabilise J h).colouring.hom γ) (P.colouring.hom ρ) := by
  have hρ : couponTrack J h γ = ρ := by
    have hc : Path.Homotopic.Quotient.mk (P.graph.copyPath (.inr c) RibbonGraph.centre
        RibbonGraph.centre) = .refl _ :=
      congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun s => Subtype.ext (by
        simp [RibbonGraph.copyPath])))
    rw [H.eq (J.incl_coupon c), hc, Path.Homotopic.Quotient.trans_refl]
    rfl
  refine (heq_of_eq (P.colouring.stabiliseHom_some J h γ)).trans ?_
  rw [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff, hρ]

/-- **Example.**  The round loop is coloured by a line, and its coupon by the scalar `c`.  In the
stabilised loop the old coupon has this scalar, and the new one the scalar `1`. -/
theorem hom_lineLoop (c : ℚ) {Γ' : RibbonGraph (lineLoop c).space}
    (J : (lineLoop c).graph.Insertion Γ') (h : Disjoint (lineLoop c).points Γ'.support)
    {p : ((lineLoop c).stabilise J h).Point} (e : Option (Fin (lineLoop c).graph.coupons))
    (γ : ((lineLoop c).stabilise J h).Track p (.inr (J.coupon e))) :
    (((lineLoop c).stabilise J h).colouring.hom γ).1 = e.elim 1 fun _ => c := by
  cases e with
  | none =>
    exact (congrArg Subtype.val ((lineLoop c).colouring.stabiliseHom_none J h γ)).trans
      (PointedSkel.eqToHom_val _)
  | some e =>
    refine (congrArg Subtype.val ((lineLoop c).colouring.stabiliseHom_some J h γ)).trans ?_
    rw [PointedSkel.comp_val, PointedSkel.comp_val, PointedSkel.eqToHom_val,
      PointedSkel.eqToHom_val, one_mul, mul_one]
    rfl

end FurtherTheory.GraphHQFT.StabilisationSanity
