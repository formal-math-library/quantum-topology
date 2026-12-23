/-
The planes, marked or not, of the unions of marked and unmarked planes.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.Pieces.Extend
import Canon.Bridge.Proofs.FactorizationHomology.Families.Pieces.PlaneLifts
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.CoveringClass
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedShrink

/-!
# Unions of marked and unmarked planes

A union of marked and unmarked planes is cut into its planes; a plane has the kind `true` when
its origin is marked.  Coherent data on covering morphisms of families of these planes extend to
covering morphisms of families of their unions, and keep the categories of the two planes.

* `markedPiece`: the marked plane and the plane.
* `markedCutting`, `isSeparated_markedCutting`: the planes of a union.
* `chosenMarkedCover_piece`: either plane is cut by itself.
* `PiecesPseudo.toMarkedPseudo`, `toMarkedPseudo_value`: the extension.
-/

open CategoryTheory InfinityCat Set Topology

noncomputable section

namespace FactorizationHomology.Bridge

open OperadicNerve MarkedPointSurface

universe w u

/-- The plane with its origin marked (`true`) or with no mark (`false`). -/
def markedPiece (b : Bool) : MarkedPointSurface.{u} where
  surface := Surface.plane false
  marks := bif b then {ModelDisk.ofPlane 0} else ∅
  not_isBoundaryPoint p _ := ModelDisk.not_isBoundaryPoint_orthant_empty p

theorem eq_origin_of_mem_markedPiece {b : Bool} {p : (markedPiece.{u} b).surface}
    (h : p ∈ (markedPiece.{u} b).marks) : p = ModelDisk.ofPlane 0 ∧ b = true := by
  cases b with
  | false => exact absurd h (Finset.notMem_empty _)
  | true => exact ⟨Finset.mem_singleton.1 h, rfl⟩

theorem origin_mem_markedPiece {b : Bool} (hb : b = true) :
    (ModelDisk.ofPlane 0 : (markedPiece.{u} b).surface) ∈ (markedPiece.{u} b).marks := by
  subst hb
  exact Finset.mem_singleton_self _

/-- The surface map of a morphism from a plane of one kind. -/
abbrev planeMapOf {a : Bool} {M : MarkedPointSurface.{u}} (f : markedPiece.{u} a ⟶ M) :
    Surface.plane.{u} false ⟶ M.surface :=
  f.1

namespace MarkedCover

variable {M : MarkedPointSurface.{u}} (c : MarkedCover M)

open scoped Classical in
/-- The kind of a plane of the cover. -/
def colour (a : Fin c.cover.card) : Bool :=
  decide (Surface.Hom.toContinuousMap (c.cover.emb a) (ModelDisk.ofPlane 0) ∈ M.marks)

/-- A plane of the cover, with its kind. -/
def incl (a : Fin c.cover.card) : markedPiece.{u} (c.colour a) ⟶ M :=
  ⟨c.cover.emb a, fun p => by
    classical
    change Surface.Hom.toContinuousMap (c.cover.emb a) p ∈ M.marks ↔ _
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain rfl := c.eq_origin a p h
      exact origin_mem_markedPiece (decide_eq_true h)
    · obtain ⟨rfl, hb⟩ := eq_origin_of_mem_markedPiece h
      exact of_decide_eq_true hb⟩

end MarkedCover

/-- The cover of a marked or unmarked plane by itself. -/
def markedSelfCover (b : Bool) : MarkedCover (markedPiece.{u} b) where
  cover :=
    { card := 1
      emb := fun _ => 𝟙 (Surface.plane.{u} false)
      disjoint := fun i j hij => absurd (Subsingleton.elim i j) hij
      cover := Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ⟨0, x,
        DFunLike.congr_fun (Surface.Hom.toContinuousMap_id (Surface.plane.{u} false)) x⟩ }
  eq_origin _ p h := by
    exact (eq_origin_of_mem_markedPiece ((congrArg (· ∈ _)
      (DFunLike.congr_fun (Surface.Hom.toContinuousMap_id (Surface.plane.{u} false)) p)).mp h)).1

theorem markedPiece_injective : Function.Injective markedPiece.{u} := fun b b' e => by
  have h : (markedPiece.{u} b).marks.Nonempty = (markedPiece.{u} b').marks.Nonempty :=
    congrArg (fun M : MarkedPointSurface.{u} => M.marks.Nonempty) e
  cases b <;> cases b'
  · rfl
  · exact absurd (h.symm ▸ Finset.singleton_nonempty _) Finset.not_nonempty_empty
  · exact absurd (h ▸ Finset.singleton_nonempty _) Finset.not_nonempty_empty
  · rfl

open scoped Classical in
/-- A cover of a union of planes with their marks at the origins, that by itself for the two
planes. -/
def chosenMarkedCover (M : MarkedPointSurface.{u}) (h : M.IsDiskUnion) : MarkedCover M :=
  if e : ∃ b, markedPiece.{u} b = M then e.choose_spec ▸ markedSelfCover e.choose
  else (nonempty_markedCover h).some

/-- The chosen cover of either plane is by itself. -/
theorem chosenMarkedCover_piece (b : Bool) (h : (markedPiece.{u} b).IsDiskUnion) :
    chosenMarkedCover _ h = markedSelfCover b := by
  have key : ∀ (b' : Bool) (e : markedPiece.{u} b' = markedPiece b),
      e ▸ markedSelfCover b' = markedSelfCover b := fun b' e => by
    obtain rfl := markedPiece_injective e
    rfl
  exact (dif_pos ⟨b, rfl⟩).trans (key _ _)

/-- The planes of the unions of marked and unmarked planes. -/
def markedCutting : Cutting MarkedPointSurface.forget.{u} markedPiece.{u}
    MarkedPointSurface.IsDiskUnion.{u} where
  card _ h := (chosenMarkedCover _ h).cover.card
  colour _ h := (chosenMarkedCover _ h).colour
  incl _ h := (chosenMarkedCover _ h).incl
  injective _ h a := Surface.injective_forget_false_map ((chosenMarkedCover _ h).cover.emb a)
  disjoint _ h _ _ hne := (chosenMarkedCover _ h).cover.disjoint hne

/-- Every marked point of a union is in one of its planes. -/
theorem coversMarks_markedCutting_union
    (X : {X : coveringClass.{u}.Wide // ∀ i, (X.fam.2 i).IsDiskUnion}) :
    CoversMarks (markedCutting.union X) := fun j q _ => by
  obtain ⟨a, p, hp⟩ := (chosenMarkedCover _ (X.2 j)).cover.exists_eq q
  refine ⟨markedCutting.place X ⟨j, a⟩, _, markedCutting.union_place X j a, ?_⟩
  have hr : ∀ {A B : MarkedPointSurface.{u}} (e : A = B) (f : B ⟶ X.1.fam.2 j),
      range (MarkedPointSurface.forget.map (eqToHom e ≫ f)) =
        range (MarkedPointSurface.forget.map f) := by
    rintro A _ rfl f
    rw [eqToHom_refl, Category.id_comp]
  rw [hr]
  exact ⟨p, hp⟩

/-- A morphism into the planes of a union covers when its composite into the union does. -/
theorem coversMarks_of_comp_union {n : ℕ} (c : Fin n → Bool)
    (X : {X : coveringClass.{u}.Wide // ∀ i, (X.fam.2 i).IsDiskUnion})
    (G : (coveringClass.{u}.pieces markedPiece c).fam ⟶
      (coveringClass.{u}.pieces markedPiece (markedCutting.flatColour X)).fam)
    (h : CoversMarks (G ≫ markedCutting.union X)) : CoversMarks G := fun l p hp => by
  obtain ⟨⟨j, a⟩, rfl⟩ := (markedCutting.place X).surjective l
  obtain ⟨u, hu⟩ : ∃ u, (markedCutting.union X).1 (markedCutting.place X ⟨j, a⟩) =
      Sum.inr ⟨j, u⟩ := ⟨_, markedCutting.union_place X j a⟩
  obtain ⟨i, e, he, x, hx⟩ := h j (MarkedPointSurface.forget.map u p) ((u.2 p).2 hp)
  obtain ⟨l', g, v, hg, hv, rfl⟩ := (Fam.compComponent_eq_inr_iff _ _ _ _).1 he
  rw [MarkedPointSurface.forget.map_comp_apply] at hx
  obtain rfl : l' = markedCutting.place X ⟨j, a⟩ := by
    by_contra hne
    exact Set.disjoint_left.1 ((markedCutting.union X).2.2 _ _ _ _ _ hne hv hu) ⟨_, rfl⟩
      ⟨p, hx.symm⟩
  obtain rfl := eq_of_heq (Sigma.mk.inj (Sum.inr.inj (hv.symm.trans hu))).2
  exact ⟨i, g, hg, x, (markedCutting.union X).2.1 _ _ _ hu hx⟩

theorem isSeparated_markedCutting :
    markedCutting.{u}.IsSeparated coveringClass.{u} where
  isOpenEmbedding a M h b := by
    let c := chosenMarkedCover _ h
    have hval : ∀ (D N : MarkedPointSurface.{u}), Topology.IsEmbedding fun g : D ⟶ N => g.1 :=
      fun D N => .subtypeVal
    have hc := c.cover.isOpenEmbedding_postcomp b
    refine ⟨(hval _ M).of_comp_iff.1 (hc.isEmbedding.comp (hval _ _)), ?_⟩
    have hr : range (fun g : markedPiece.{u} a ⟶ markedPiece (c.colour b) => g ≫ c.incl b) =
        planeMapOf ⁻¹' range (fun g : Surface.plane.{u} false ⟶ Surface.plane.{u} false =>
          g ≫ c.cover.emb b) := by
      refine Subset.antisymm ?_ fun f hf => ?_
      · rintro _ ⟨g, rfl⟩
        exact ⟨g.1, rfl⟩
      · obtain ⟨g, hg⟩ := hf
        have hg' : ∀ p, (Surface.forget false).map g p ∈ (markedPiece.{u} (c.colour b)).marks ↔
            p ∈ (markedPiece.{u} a).marks := fun p =>
          ((c.incl b).2 _).symm.trans (Iff.trans (Iff.of_eq (congrArg (· ∈ M.marks)
            (((Surface.forget false).map_comp_apply g (c.cover.emb b) p).symm.trans
              (congrArg (fun φ => (Surface.forget false).map φ p) hg)))) (f.2 p))
        exact ⟨⟨g, hg'⟩, Subtype.ext hg⟩
    exact hr ▸ hc.isOpen_range.preimage (hval _ M).continuous
  exists_factor a M h f := by
    let c := chosenMarkedCover _ h
    obtain ⟨b, g, hg⟩ := c.cover.exists_plane_factor (planeMapOf f)
    have hg' : ∀ p, (Surface.forget false).map g p ∈ (markedPiece.{u} (c.colour b)).marks ↔
        p ∈ (markedPiece.{u} a).marks := fun p =>
      ((c.incl b).2 _).symm.trans (Iff.trans (Iff.of_eq (congrArg (· ∈ M.marks)
        (((Surface.forget false).map_comp_apply g (c.cover.emb b) p).symm.trans
          (congrArg (fun φ => (Surface.forget false).map φ p) hg)))) (f.2 p))
    exact ⟨b, ⟨g, hg'⟩, Subtype.ext hg⟩
  eq_of_factor a M h b b' g g' e := by
    have hx := congrArg
      (fun φ => Surface.Hom.toContinuousMap (planeMapOf φ) (ModelDisk.ofPlane 0)) e
    exact ((chosenMarkedCover _ h).cover.eq_of_eq hx).1
  mem_union := coversMarks_markedCutting_union
  mem_of_comp := coversMarks_of_comp_union

theorem isDiskUnion_markedPiece (b : Bool) : (markedPiece.{u} b).IsDiskUnion := by
  refine ⟨1, fun _ => markedPiece b, fun _ => 𝟙 _, fun _ => ?_, fun i j hij =>
    absurd (Subsingleton.elim i j) hij, Set.eq_univ_of_forall fun x =>
      Set.mem_iUnion.2 ⟨0, x, MarkedPointSurface.forget.map_id_apply _ x⟩⟩
  cases b
  · exact .inl rfl
  · exact .inr rfl

/-- The only plane of one of the two planes has its kind. -/
theorem markedCutting_colour_piece {b : Bool} (h : (markedPiece.{u} b).IsDiskUnion)
    (a : Fin (markedCutting.card _ h)) : markedCutting.colour _ h a = b := by
  let c := chosenMarkedCover _ h
  have hall : ∀ x : Fin c.cover.card, x = a := fun x => by
    have : c.cover.card = 1 := DiskCover.card_eq_one c.cover
    have ha : (a : ℕ) < c.cover.card := a.2
    exact Fin.ext (by have := x.2; omega)
  obtain ⟨x, p, hp⟩ := c.cover.exists_eq (ModelDisk.ofPlane 0)
  obtain rfl := hall x
  change c.colour x = b
  cases b with
  | false =>
    refine Bool.eq_false_iff.2 fun hx => ?_
    classical
    exact absurd (of_decide_eq_true hx) (Finset.notMem_empty _)
  | true =>
    classical
    have hm : Surface.Hom.toContinuousMap (c.cover.emb x) p ∈ (markedPiece.{u} true).marks :=
      Finset.mem_singleton.2 hp
    obtain rfl := c.eq_origin x p hm
    exact decide_eq_true hm

namespace PiecesPseudo

variable {k : Type w} [CommRing k] {A : Bool → Pr.{w, w, w+1} k}
  (V : PiecesPseudo k coveringClass.{w + 1} markedPiece.{w + 1} A)

/-- Coherent data on covering morphisms of families of unions of marked and unmarked planes. -/
def toMarkedPseudo : FamPseudoOn k coveringClass.{w + 1} MarkedPointSurface.IsDiskUnion :=
  V.extend isSeparated_markedCutting

/-- The category of either plane is that of the data. -/
theorem toMarkedPseudo_value (b : Bool) (h : (markedPiece.{w + 1} b).IsDiskUnion) :
    V.toMarkedPseudo.value (markedPiece b) h = A b := by
  have hc : markedCutting.card _ h = 1 := DiskCover.card_eq_one _
  exact (markedCutting.value_eq_of_card_eq_one A hc ⟨0, zero_lt_one.trans_eq hc.symm⟩).trans
    (congrArg A (markedCutting_colour_piece h _))

end PiecesPseudo

end FactorizationHomology.Bridge

end
