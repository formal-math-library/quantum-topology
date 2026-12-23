import Canon.AlgebraicTopology.Quasicategory.Fundamental

universe u

open CategoryTheory SimplicialCategory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Limits Simplicial

namespace SSet.WideningPreservesFatColimits

/-- The inner horn `Λ[2, 1]` is not a quasi-category: a filler of the identity `Λ[2, 1] ⟶ Λ[2, 1]`
along `Λ[2, 1] ⊆ Δ[2]` would send the top simplex of `Δ[2]` to a 2-simplex of the horn that meets
every vertex, and the horn has none.

See more: Barwick, On the algebraic K-theory of higher categories, Recollection 2.6.
Catalogue: ht-def-colimit-preserving-functor. -/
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
Catalogue: ht-def-colimit-preserving-functor. -/
theorem quasicategory_stdSimplex_zero : (Δ[0] : SSet.{u}).Quasicategory :=
  ⟨fun _ _ _ _ _ ↦ ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩

/-- A simplicial set `Y` into which any two maps agree.

See more: Barwick, On the algebraic K-theory of higher categories, Recollection 2.6.
Catalogue: ht-def-colimit-preserving-functor. -/
def HomSub (Y : SSet.{u}) : Prop := ∀ ⦃Z : SSet.{u}⦄ (a b : Z ⟶ Y), a = b

/-- A simplicial set `Y` into which every simplicial set maps.

See more: Barwick, On the algebraic K-theory of higher categories, Recollection 2.6.
Catalogue: ht-def-colimit-preserving-functor. -/
def HomNe (Y : SSet.{u}) : Prop := ∀ Z : SSet.{u}, Nonempty (Z ⟶ Y)

/-- Any two maps into an iterated exponential `(Δ⁰)^{L, M}` agree.

See more: Barwick, On the algebraic K-theory of higher categories, Recollection 2.6.
Catalogue: ht-def-colimit-preserving-functor. -/
theorem homSub_ihom_ihom (L M : SSet.{u}) :
    HomSub ((ihom L).obj ((ihom M).obj (Δ[0] : SSet.{u}))) :=
  fun _ _ _ ↦ uncurry_injective (uncurry_injective (stdSimplex.isTerminalObj₀.hom_ext _ _))

/-- Any two maps into the cocone space of a diagram in `Δ⁰` agree.

See more: Barwick, On the algebraic K-theory of higher categories, Recollection 2.6.
Catalogue: ht-def-colimit-preserving-functor. -/
theorem homSub_coconeSpace {K : SSet.{u}} (p : K ⟶ Δ[0]) : HomSub (coconeSpace p) :=
  fun _ _ _ ↦ pullback.hom_ext (homSub_ihom_ihom _ _ _ _)
    (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- Every simplicial set maps to the cocone space of a diagram in `Δ⁰`.

See more: Barwick, On the algebraic K-theory of higher categories, Recollection 2.6.
Catalogue: ht-def-colimit-preserving-functor. -/
theorem homNe_coconeSpace {K : SSet.{u}} (p : K ⟶ Δ[0]) : HomNe (coconeSpace p) :=
  fun Z ↦ ⟨pullback.lift (curry (curry (stdSimplex.isTerminalObj₀.from _)))
    (stdSimplex.isTerminalObj₀.from Z)
    (CartesianMonoidalCategory.hom_ext _ _ (homSub_ihom_ihom _ _ _ _)
      (homSub_ihom_ihom _ _ _ _))⟩

/-- A vertex of a simplicial set `Y` into which maps exist and agree is initial
(`SSet.IsHomInitial`): each mapping space is again such a simplicial set, so its map to the
point is an isomorphism, hence a trivial fibration.

See more: Barwick, On the algebraic K-theory of higher categories, Recollection 2.6.
Catalogue: ht-def-colimit-preserving-functor. -/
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

/-- Every map `f : C′ ⟶ Δ⁰` out of an arbitrary simplicial set `C′` preserves all `𝔄`-shaped
colimits, for an arbitrary set `𝔄` of shapes: the image cocone is the one vertex of the cocone
space in `Δ⁰`, which is initial.
See more: Barwick, On the algebraic K-theory of higher categories, Recollection 2.6.
Catalogue: ht-def-colimit-preserving-functor. -/
theorem preservesFatColimitsOfShapes_to_stdSimplex_zero (𝔄 : Set SSet.{u}) {C' : SSet.{u}}
    (f : C' ⟶ Δ[0]) : PreservesFatColimitsOfShapes 𝔄 f := by
  intro K _ p c _
  have hv : ∀ {Y : SSet.{u}}, HomSub Y → ∀ x y : Y _⦋0⦌, x = y :=
    fun hs _ _ ↦ yonedaEquiv.symm.injective (hs _ _)
  refine ⟨yonedaEquiv (homNe_coconeSpace (p ≫ f) _).some, ?_, ?_,
    isHomInitial_of (homSub_coconeSpace _) (homNe_coconeSpace _) _⟩
  · exact hv (fun _ _ _ ↦ stdSimplex.isTerminalObj₀.hom_ext _ _) _ _
  · exact hv (homSub_ihom_ihom _ _) _ _

/-- `Fun_𝔄(C′, Δ⁰)` is the whole of `Fun(C′, Δ⁰)`, for arbitrary `C′` and `𝔄`.
See more: Barwick, On the algebraic K-theory of higher categories, Recollection 2.6.
Catalogue: ht-def-colimit-preserving-functor. -/
theorem funPreservingFatColimits_stdSimplex_zero (𝔄 : Set SSet.{u}) (C' : SSet.{u}) :
    funPreservingFatColimits 𝔄 C' Δ[0] = ⊤ :=
  le_antisymm le_top fun _ _ _ _ ↦ preservesFatColimitsOfShapes_to_stdSimplex_zero _ _

/-- The witness of the width: `Λ[2, 1]` is no ∞-category (`not_quasicategory_horn`); the map
`Λ[2, 1] ⟶ Δ⁰` preserves all colimits of the family `{Λ[2, 1]}` in the sense of
`SSet.PreservesFatColimitsOfShapes`, and `Fun_{{Λ[2, 1]}}(Λ[2, 1], Δ⁰)` is all of
`Fun(Λ[2, 1], Δ⁰)` in the sense of `SSet.funPreservingFatColimits`. Both the source `C′` and the
one shape of `𝔄` are the horn. The target is the point, so the witness is degenerate in its
target (every cocone space in `Δ⁰` is terminal).
See more: Barwick, On the algebraic K-theory of higher categories, Recollection 2.6.
Catalogue: ht-def-colimit-preserving-functor. -/
theorem preservesFatColimitsOfShapes_horn :
    PreservesFatColimitsOfShapes {(Λ[2, 1] : SSet.{u})}
        (stdSimplex.isTerminalObj₀.from (Λ[2, 1] : SSet.{u})) ∧
      funPreservingFatColimits {(Λ[2, 1] : SSet.{u})} Λ[2, 1] Δ[0] = ⊤ ∧
        ¬ (Λ[2, 1] : SSet.{u}).Quasicategory :=
  ⟨preservesFatColimitsOfShapes_to_stdSimplex_zero _ _,
    funPreservingFatColimits_stdSimplex_zero _ _, not_quasicategory_horn⟩

/-- One instance among ∞-categories: for the ∞-categories `C′ = C = Δ⁰` and the family `{Δ⁰}` of
∞-categories, the identity of `Δ⁰` preserves all `{Δ⁰}`-shaped colimits.
See more: Barwick, On the algebraic K-theory of higher categories, Recollection 2.6.
Catalogue: ht-def-colimit-preserving-functor. -/
theorem preservesFatColimitsOfShapes_printed :
    (Δ[0] : SSet.{u}).Quasicategory ∧
      PreservesFatColimitsOfShapes {(Δ[0] : SSet.{u})} (𝟙 (Δ[0] : SSet.{u})) :=
  ⟨quasicategory_stdSimplex_zero, preservesFatColimitsOfShapes_to_stdSimplex_zero _ _⟩

end SSet.WideningPreservesFatColimits
