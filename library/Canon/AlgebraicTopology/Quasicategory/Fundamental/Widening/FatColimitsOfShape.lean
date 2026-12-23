import Canon.AlgebraicTopology.Quasicategory.Fundamental

universe u

open CategoryTheory SimplicialCategory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Limits Simplicial

namespace SSet.WideningFatColimitsOfShape

/-- The inner horn `Λ[2, 1]` is not a quasi-category: a filler of the identity `Λ[2, 1] ⟶ Λ[2, 1]`
along `Λ[2, 1] ⊆ Δ[2]` would send the top simplex of `Δ[2]` to a 2-simplex of the horn that meets
every vertex, and the horn has none.

See more: Barwick, On the algebraic K-theory of higher categories, Recollection 2.6.
Catalogue: ht-def-cocompleteness-relative-to-a-diagram-shape. -/
theorem not_quasicategory_horn : ¬ (Λ[2, 1] : SSet.{u}).Quasicategory := by
  intro h
  obtain ⟨σ, hσ⟩ := h.hornFilling' (n := 0) (i := 1) (𝟙 _) (by decide) (by decide)
  let id₂ : Δ[2] _⦋2⦌ := stdSimplex.objEquiv.symm (𝟙 _)
  have hv (k : Fin 3) : ((σ.app _ id₂).1 : Δ[2] _⦋2⦌) k = k := by
    let f := (SimplexCategory.const ⦋0⦌ ⦋2⦌ k).op
    have hm : Δ[2].map f id₂ ∈ (Λ[2, 1] : Δ[2].Subcomplex).obj _ := by
      rw [horn_obj_zero]; trivial
    have h1 : σ.app _ (Δ[2].map f id₂) = ⟨_, hm⟩ :=
      (congr_arg (fun t => t.app _ (⟨_, hm⟩ : (Λ[2, 1] : SSet.{u}) _⦋0⦌)) hσ).symm
    exact congr_arg (fun t : (Λ[2, 1] : SSet.{u}) _⦋0⦌ => (t.1 : Δ[2] _⦋0⦌) 0)
      ((NatTrans.naturality_apply σ f id₂).symm.trans h1)
  refine (σ.app _ id₂).2 (Set.eq_univ_of_forall fun j => Or.inl ⟨j, ?_⟩)
  exact hv j

/-- The point `Δ⁰` is a quasi-category: every horn in it fills, `Δ⁰` being terminal.

See more: Barwick, On the algebraic K-theory of higher categories, Recollection 2.6.
Catalogue: ht-def-cocompleteness-relative-to-a-diagram-shape. -/
theorem quasicategory_stdSimplex_zero : (Δ[0] : SSet.{u}).Quasicategory :=
  ⟨fun _ _ _ _ _ ↦ ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩

/-- A simplicial set `Y` into which any two maps agree.

See more: Barwick, On the algebraic K-theory of higher categories, Recollection 2.6.
Catalogue: ht-def-cocompleteness-relative-to-a-diagram-shape. -/
def HomSub (Y : SSet.{u}) : Prop := ∀ ⦃Z : SSet.{u}⦄ (a b : Z ⟶ Y), a = b

/-- A simplicial set `Y` into which every simplicial set maps.

See more: Barwick, On the algebraic K-theory of higher categories, Recollection 2.6.
Catalogue: ht-def-cocompleteness-relative-to-a-diagram-shape. -/
def HomNe (Y : SSet.{u}) : Prop := ∀ Z : SSet.{u}, Nonempty (Z ⟶ Y)

/-- Any two maps into the cocone space of a diagram `K ⟶ Δ⁰` agree: any two maps into `Δ⁰`
agree, and so do any two maps into an exponential or a pullback of such simplicial sets.

See more: Barwick, On the algebraic K-theory of higher categories, Recollection 2.6.
Catalogue: ht-def-cocompleteness-relative-to-a-diagram-shape. -/
theorem homSub_coconeSpace {K : SSet.{u}} (p : K ⟶ Δ[0]) : HomSub (coconeSpace p) := by
  have h0 : HomSub (Δ[0] : SSet.{u}) := fun _ _ _ ↦ stdSimplex.isTerminalObj₀.hom_ext _ _
  have hi : ∀ {L Y : SSet.{u}}, HomSub Y → HomSub ((ihom L).obj Y) :=
    fun h _ _ _ ↦ uncurry_injective (h _ _)
  exact fun _ _ _ ↦ pullback.hom_ext (hi (hi h0) _ _) (h0 _ _)

/-- Every simplicial set maps to the cocone space of a diagram in `Δ⁰`.

See more: Barwick, On the algebraic K-theory of higher categories, Recollection 2.6.
Catalogue: ht-def-cocompleteness-relative-to-a-diagram-shape. -/
theorem homNe_coconeSpace {K : SSet.{u}} (p : K ⟶ Δ[0]) : HomNe (coconeSpace p) := by
  have h0 : HomSub (Δ[0] : SSet.{u}) := fun _ _ _ ↦ stdSimplex.isTerminalObj₀.hom_ext _ _
  have hi : ∀ {L Y : SSet.{u}}, HomSub Y → HomSub ((ihom L).obj Y) :=
    fun h _ _ _ ↦ uncurry_injective (h _ _)
  have n0 : HomNe (Δ[0] : SSet.{u}) := fun Z ↦ ⟨stdSimplex.isTerminalObj₀.from Z⟩
  have ni : ∀ {L Y : SSet.{u}}, HomNe Y → HomNe ((ihom L).obj Y) :=
    fun h _ ↦ ⟨curry (h _).some⟩
  exact fun Z ↦ ⟨pullback.lift (ni (ni n0) Z).some (n0 Z).some
    (CartesianMonoidalCategory.hom_ext _ _ (hi (hi h0) _ _) (hi (hi h0) _ _))⟩

/-- A vertex of a simplicial set `Y` into which maps exist and agree is initial
(`SSet.IsHomInitial`): each mapping space is again such a simplicial set, so its map to the
point is an isomorphism, hence a trivial fibration.

See more: Barwick, On the algebraic K-theory of higher categories, Recollection 2.6.
Catalogue: ht-def-cocompleteness-relative-to-a-diagram-shape. -/
theorem isHomInitial_of {Y : SSet.{u}} (hs : HomSub Y) (hn : HomNe Y) (x : Y _⦋0⦌) :
    IsHomInitial Y x := by
  have h0 : HomSub (Δ[0] : SSet.{u}) := fun _ _ _ ↦ stdSimplex.isTerminalObj₀.hom_ext _ _
  have n0 : HomNe (Δ[0] : SSet.{u}) := fun Z ↦ ⟨stdSimplex.isTerminalObj₀.from Z⟩
  intro y
  have hsH : HomSub (Y.homSpace x y) := by
    unfold homSpace
    exact fun _ _ _ ↦ pullback.hom_ext (uncurry_injective (hs _ _)) (h0 _ _)
  have hnH : HomNe (Y.homSpace x y) := by
    unfold homSpace
    exact fun Z ↦ ⟨pullback.lift (curry (hn _).some) (n0 Z).some
      (CartesianMonoidalCategory.hom_ext _ _ (hs _ _) (hs _ _))⟩
  have : IsIso (toUnit (Y.homSpace x y)) :=
    ⟨⟨(hnH _).some, hsH _ _, isTerminalTensorUnit.hom_ext _ _⟩⟩
  exact MorphismProperty.rlp_of_isIso _ _

/-- The point `Δ⁰` admits colimits of every shape `K`, an arbitrary simplicial set: the cocone
space of a diagram `K ⟶ Δ⁰` has a vertex, and every vertex of it is initial.
See more: Barwick, On the algebraic K-theory of higher categories, Recollection 2.6.
Catalogue: ht-def-cocompleteness-relative-to-a-diagram-shape. -/
theorem hasFatColimitsOfShape_stdSimplex_zero (K : SSet.{u}) : HasFatColimitsOfShape K Δ[0] :=
  fun p ↦ ⟨yonedaEquiv (homNe_coconeSpace p _).some,
    isHomInitial_of (homSub_coconeSpace p) (homNe_coconeSpace p) _⟩

/-- The witness of the width: the shape `Λ[2, 1]` is no ∞-category (`not_quasicategory_horn`),
and `Δ⁰` admits all `Λ[2, 1]`-shaped colimits, and all colimits of the family `{Λ[2, 1]}`, in the
sense of `SSet.HasFatColimitsOfShape` and `SSet.HasFatColimitsOfShapes`. The target is the point,
so the witness is degenerate in its target (every cocone space in `Δ⁰` is a point); the shape
is the instance that the source excludes.
See more: Barwick, On the algebraic K-theory of higher categories, Recollection 2.6.
Catalogue: ht-def-cocompleteness-relative-to-a-diagram-shape. -/
theorem hasFatColimitsOfShape_horn :
    HasFatColimitsOfShape Λ[2, 1] (Δ[0] : SSet.{u}) ∧
      HasFatColimitsOfShapes {(Λ[2, 1] : SSet.{u})} Δ[0] ∧
        ¬ (Λ[2, 1] : SSet.{u}).Quasicategory :=
  ⟨hasFatColimitsOfShape_stdSimplex_zero _,
    fun K hK ↦ by rw [Set.mem_singleton_iff.1 hK]; exact hasFatColimitsOfShape_stdSimplex_zero _,
    not_quasicategory_horn⟩

/-- One instance of the printed case: the shape `Δ⁰` and the target `Δ⁰` are ∞-categories, and `Δ⁰`
admits all `Δ⁰`-shaped colimits.
See more: Barwick, On the algebraic K-theory of higher categories, Recollection 2.6.
Catalogue: ht-def-cocompleteness-relative-to-a-diagram-shape. -/
theorem hasFatColimitsOfShape_printed :
    (Δ[0] : SSet.{u}).Quasicategory ∧ HasFatColimitsOfShape Δ[0] (Δ[0] : SSet.{u}) :=
  ⟨quasicategory_stdSimplex_zero, hasFatColimitsOfShape_stdSimplex_zero _⟩

end SSet.WideningFatColimitsOfShape
