import Canon.HigherCat.LevelwiseHolim
import Canon.HigherCat.LevelwiseHolim.Cone
import Canon.HigherCat.CoherentNat.Sanity
import Canon.Lemmas.HigherCat.CoherentDiscrete
import Canon.Lemmas.HigherCat.CoherentYoneda
import Canon.Lemmas.FurtherTheorems.TangleHypothesis.TargetInvariance

/-!
# Tests for homotopy limits of n-uple simplicial spaces

* The projections of a point are joined by paths over the arrows of the diagram, and agree
  strictly when the values have only constant paths.
* The homotopy limit is not the limit: over `{0 < 1}` the constant diagram at an arc has points
  with different projections.
* The homotopy limit of the empty diagram is a point at every level.
* The path over an identity arrow is degenerate, and over a discrete shape the homotopy limit is
  the product.
* For a diagram of sets it is the limit, and for an exchange of two points it is empty.
* A levelwise weak equivalence of diagrams of Kan complexes induces a weak equivalence of the
  homotopy limits.
* An initial object of the shape makes its projection a weak equivalence; for a constant diagram
  the points are the maps out of the nerve of the shape.
* A strict cone, in particular any family of maps into a discrete diagram, gives a map into the
  homotopy limit with the components of the cone as projections.
-/

namespace HigherCat

namespace LevelwiseHolimSanity

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

set_option backward.isDefEq.respectTransparency false

universe u

variable {n : ℕ} {J : Type} [SmallCategory J]

/-- The point through which the values of a family are read. -/
abbrev sec (m : ℕ) : (Δ[m] : SSet.{u}) ⟶ (𝟙_ SSet.{u}) ⊗ Δ[m] ⊗ Δ[0] :=
  CartesianMonoidalCategory.lift (toUnit _) (CartesianMonoidalCategory.lift (𝟙 _)
    (SSet.stdSimplex.isTerminalObj₀.from _))

/-- The points through which the values of a family are read are compatible with the simplicial
operators. -/
theorem map_comp_sec {m m' : ℕ} (θ : ⦋m⦌ ⟶ ⦋m'⦌) :
    SSet.stdSimplex.map θ ≫ sec m' =
      sec.{u} m ≫ (𝟙_ SSet.{u}) ◁ (SSet.stdSimplex.map θ ▷ Δ[0]) := by
  apply CartesianMonoidalCategory.hom_ext
  · exact toUnit_unique _ _
  · apply CartesianMonoidalCategory.hom_ext
    · simp [sec]
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The value of a projection on a vertex. -/
theorem π_app_vertex (X : J ⥤ NUpleSimplicialSpace.{u} n) (K : (Fin n → SimplexCategory)ᵒᵖ)
    (φ : ((levelwiseHolim X).obj K) _⦋0⦌) (j : J) :
    ((levelwiseHolim.π X j).app K).app _ φ =
      SSet.yonedaEquiv (sec 0 ≫ φ.1 0 (ComposableArrows.mk₀ j)) := by
  show SSet.yonedaEquiv (CoherentFamily.evalAt (F := 𝟙_ (J ⥤ SSet.{u})) j PUnit.unit φ.1) = _
  refine congrArg (fun t => SSet.yonedaEquiv (t ≫ φ.1 0 (ComposableArrows.mk₀ j))) ?_
  apply CartesianMonoidalCategory.hom_ext
  · exact toUnit_unique _ _
  · apply CartesianMonoidalCategory.hom_ext
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- Over an arrow `g : j ⟶ j'` a point of the homotopy limit gives a path from the image of its
projection at `j` to its projection at `j'`. -/
theorem exists_path (X : J ⥤ NUpleSimplicialSpace.{u} n) (K : (Fin n → SimplexCategory)ᵒᵖ)
    (φ : ((levelwiseHolim X).obj K) _⦋0⦌) {j j' : J} (g : j ⟶ j') :
    ∃ e : ((X.obj j').obj K) _⦋1⦌,
      ((X.obj j').obj K).δ 1 e =
        ((X.map g).app K).app _ (((levelwiseHolim.π X j).app K).app _ φ) ∧
      ((X.obj j').obj K).δ 0 e = ((levelwiseHolim.π X j').app K).app _ φ := by
  refine ⟨SSet.yonedaEquiv (sec 1 ≫ φ.1 1 (ComposableArrows.mk₁ g)), ?_, ?_⟩
  · rw [π_app_vertex]
    refine (SSet.yonedaEquiv_naturality (SimplexCategory.δ 1) _).trans ?_
    refine Eq.trans ?_ (SSet.yonedaEquiv_comp _ _)
    rw [← Category.assoc, map_comp_sec, Category.assoc, Category.assoc]
    exact congrArg (fun t => SSet.yonedaEquiv (sec 0 ≫ t))
      (CoherentNatSanity.edge_source (F := 𝟙_ (J ⥤ SSet.{u})) φ g)
  · rw [π_app_vertex]
    refine (SSet.yonedaEquiv_naturality (SimplexCategory.δ 0) _).trans ?_
    rw [← Category.assoc, map_comp_sec, Category.assoc]
    refine congrArg (fun t => SSet.yonedaEquiv (sec 0 ≫ t))
      ((CoherentNatSanity.edge_target (F := 𝟙_ (J ⥤ SSet.{u})) φ g).trans ?_)
    exact (congrArg (· ≫ φ.1 0 (ComposableArrows.mk₀ j'))
      (show (𝟙_ (J ⥤ SSet.{u})).map g ▷ ((Δ[0] : SSet.{u}) ⊗ Δ[0]) = 𝟙 _ from
        MonoidalCategory.id_whiskerRight _ _)).trans (Category.id_comp _)

/-- Into values with only constant paths the projections commute with the diagram: the homotopy
limit maps to the limit. -/
theorem π_map_of_hasConstantPaths (X : J ⥤ NUpleSimplicialSpace.{u} n) {j j' : J} (g : j ⟶ j')
    (h : ∀ K, HasConstantPaths ((X.obj j').obj K)) :
    levelwiseHolim.π X j ≫ X.map g = levelwiseHolim.π X j' := by
  refine NatTrans.ext (funext fun K => ?_)
  exact (coherentNat.evalAt_map (F := 𝟙_ (J ⥤ SSet.{u}))
    (G := X ⋙ (evaluation _ _).obj K) g (h K) PUnit.unit).symm

/-- The homotopy limit is not the limit: for the constant diagram at an arc over `{0 < 1}` it has
a point whose two projections differ, although the map of the diagram is the identity. -/
theorem exists_π_ne :
    ∃ φ : ((levelwiseHolim ((Functor.const (Fin 2)).obj
        ((Functor.const (Fin 0 → SimplexCategory)ᵒᵖ).obj (nerve (Fin 2))))).obj
          (op fun i => i.elim0)) _⦋0⦌,
      ((levelwiseHolim.π _ 0).app _).app _ φ ≠ ((levelwiseHolim.π _ 1).app _).app _ φ := by
  let f : CoherentFamily (𝟙_ (Fin 2 ⥤ SSet.{0})) ((Functor.const (Fin 2)).obj (nerve (Fin 2)))
      (SSet.stdSimplex.obj ⦋0⦌) :=
    fun m σ => snd _ _ ≫ fst _ _ ≫ SSet.yonedaEquiv.symm σ
  have hf : f.IsCoherent := by
    intro k m θ σ
    simp only [f, Functor.const_obj_obj, Functor.const_obj_map]
    erw [← SSet.yonedaEquiv_symm_naturality_left]
    ext q a
    rfl
  refine ⟨⟨f, hf⟩, fun h => ?_⟩
  have hv : ∀ i : Fin 2, sec 0 ≫ f 0 (ComposableArrows.mk₀ i) =
      SSet.yonedaEquiv.symm (ComposableArrows.mk₀ i : (nerve (Fin 2)).obj (op ⦋0⦌)) := fun i => by
    refine Eq.trans ?_ (Category.id_comp _)
    simp [f, sec]
  rw [π_app_vertex, π_app_vertex] at h
  have h' : ComposableArrows.mk₀ (0 : Fin 2) = ComposableArrows.mk₀ 1 :=
    SSet.yonedaEquiv.symm.injective
      ((hv 0).symm.trans ((SSet.yonedaEquiv.injective h).trans (hv 1)))
  exact absurd (congrArg (fun τ : ComposableArrows (Fin 2) 0 => τ.obj 0) h') (by decide)

/-- The homotopy limit of the empty diagram is a point at every level. -/
theorem isEmpty_levels [IsEmpty J] (X : J ⥤ NUpleSimplicialSpace.{u} n)
    (K : (Fin n → SimplexCategory)ᵒᵖ) (q : SimplexCategoryᵒᵖ) :
    Nonempty (Unique (((levelwiseHolim X).obj K).obj q)) :=
  ⟨⟨⟨⟨fun _ σ => @isEmptyElim J _ (fun _ => _) (σ.obj 0),
      fun _ _ _ σ => @isEmptyElim J _ (fun _ => _) (σ.obj 0)⟩⟩,
    fun _ => Subtype.ext (funext fun _ => funext fun σ => @isEmptyElim J _ (fun _ => _) (σ.obj 0))⟩⟩

/-- Every strict cone factors through the homotopy limit: the limit maps to it compatibly with
the projections. -/
theorem exists_map_of_cone (X : J ⥤ NUpleSimplicialSpace.{u} n) {Y : NUpleSimplicialSpace.{u} n}
    (c : (Functor.const J).obj Y ⟶ X) :
    ∃ h : Y ⟶ levelwiseHolim X, ∀ j, h ≫ levelwiseHolim.π X j = c.app j := by
  refine ⟨levelwiseHolim.lift X c, fun j => NatTrans.ext (funext fun K =>
    SSet.hom_ext fun q => ConcreteCategory.hom_ext _ _ fun z => ?_)⟩
  show SSet.yonedaEquiv (CoherentFamily.evalAt (F := 𝟙_ (J ⥤ SSet.{u})) j PUnit.unit
    ((constFamily (J := J) z).postcomp
      (Functor.whiskerRight c ((evaluation _ _).obj K)))) = _
  have h : CoherentFamily.evalAt (F := 𝟙_ (J ⥤ SSet.{u})) j PUnit.unit
      ((constFamily (J := J) z).postcomp (Functor.whiskerRight c ((evaluation _ _).obj K))) =
        SSet.yonedaEquiv.symm z ≫ (c.app j).app K := by
    ext r a
    rfl
  rw [h, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rfl

/-- Over a discrete category the homotopy limit receives every family of maps to the values, as a
product does. -/
theorem exists_map_of_discrete {ι : Type} (X : Discrete ι ⥤ NUpleSimplicialSpace.{u} n)
    {Y : NUpleSimplicialSpace.{u} n} (f : ∀ i, Y ⟶ X.obj ⟨i⟩) :
    ∃ h : Y ⟶ levelwiseHolim X, ∀ i, h ≫ levelwiseHolim.π X ⟨i⟩ = f i :=
  (exists_map_of_cone X (Discrete.natTrans fun i => f i.as)).imp fun _ hh i => hh ⟨i⟩

/-! ### Identity arrows and discrete shapes -/

/-- The path that a point of the homotopy limit gives over an identity arrow is the degenerate
edge at its projection. -/
theorem path_id (X : J ⥤ NUpleSimplicialSpace.{u} n) (K : (Fin n → SimplexCategory)ᵒᵖ)
    (φ : ((levelwiseHolim X).obj K) _⦋0⦌) (j : J) :
    SSet.yonedaEquiv (sec 1 ≫ φ.1 1 (ComposableArrows.mk₁ (𝟙 j))) =
      ((X.obj j).obj K).σ 0 (((levelwiseHolim.π X j).app K).app _ φ) := by
  rw [π_app_vertex]
  refine Eq.trans ?_ (SSet.yonedaEquiv_naturality (SimplexCategory.σ 0) _).symm
  rw [← Category.assoc, map_comp_sec, Category.assoc]
  exact congrArg (fun t => SSet.yonedaEquiv (sec 1 ≫ t))
    (CoherentNatSanity.identity_chain (F := 𝟙_ (J ⥤ SSet.{u})) φ j)

/-- The inclusion at the point and at the vertex of `Δ[0]` is inverse to the projection onto the
parameter object. -/
theorem snd_snd_lift (K : SSet.{u}) :
    (snd (𝟙_ SSet.{u}) (Δ[0] ⊗ K) ≫ snd _ _) ≫
      CartesianMonoidalCategory.lift (SSet.const (Y := 𝟙_ SSet.{u}) PUnit.unit)
        (CartesianMonoidalCategory.lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 K)) =
      𝟙 _ := by
  apply CartesianMonoidalCategory.hom_ext
  · exact toUnit_unique _ _
  · apply CartesianMonoidalCategory.hom_ext
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    · simp

/-- Over a discrete shape a coherent family from the point is determined by its values at the
objects: every chain is degenerate. -/
theorem family_ext_discrete {ι : Type} {G : Discrete ι ⥤ SSet.{u}} {K : SSet.{u}}
    {φ ψ : CoherentFamily (𝟙_ (Discrete ι ⥤ SSet.{u})) G K} (hφ : φ.IsCoherent)
    (hψ : ψ.IsCoherent)
    (h : ∀ i, φ.evalAt i PUnit.unit = ψ.evalAt i PUnit.unit) : φ = ψ := by
  have h0 : ∀ i, φ 0 (ComposableArrows.mk₀ i) = ψ 0 (ComposableArrows.mk₀ i) := by
    intro i
    have := congrArg (fun t => (snd (𝟙_ SSet.{u}) (Δ[0] ⊗ K) ≫ snd _ _) ≫ t) (h i)
    simp only [CoherentFamily.evalAt] at this
    erw [← Category.assoc, ← Category.assoc, snd_snd_lift, Category.id_comp,
      Category.id_comp] at this
    exact this
  funext m σ
  have hobj : ∀ k, σ.obj k = σ.right := fun k =>
    Discrete.ext (Discrete.eq_of_hom (σ.map (homOfLE (Fin.le_last k))))
  have e : (nerve (Discrete ι)).map (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0).op
      (ComposableArrows.mk₀ σ.right) = σ :=
    ComposableArrows.ext (fun k => (hobj k).symm) fun _ _ => Subsingleton.elim _ _
  have a : (ComposableArrows.mk₀ σ.right).left ⟶ σ.left := Discrete.eqToHom (congrArg
    Discrete.as (hobj 0)).symm
  have key : ∀ χ : CoherentFamily (𝟙_ (Discrete ι ⥤ SSet.{u})) G K, χ.IsCoherent →
      χ m σ = (𝟙_ SSet.{u}) ◁ (SSet.stdSimplex.map (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0) ▷ K) ≫
        χ 0 (ComposableArrows.mk₀ σ.right) := by
    intro χ hχ
    have := hχ.eq_of_eq (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0) (ComposableArrows.mk₀ σ.right) e a
      (𝟙 σ.right) (Subsingleton.elim _ _) (Subsingleton.elim _ _)
    erw [MonoidalCategory.id_whiskerRight, Category.id_comp, G.map_id, Category.comp_id] at this
    exact this
  rw [key φ hφ, key ψ hψ, h0]

/-- Over a discrete category the homotopy limit is the product: a family of maps to the values
comes from exactly one map to it. -/
theorem existsUnique_map_of_discrete {ι : Type} (X : Discrete ι ⥤ NUpleSimplicialSpace.{u} n)
    {Y : NUpleSimplicialSpace.{u} n} (f : ∀ i, Y ⟶ X.obj ⟨i⟩) :
    ∃! h : Y ⟶ levelwiseHolim X, ∀ i, h ≫ levelwiseHolim.π X ⟨i⟩ = f i := by
  obtain ⟨h, hh⟩ := exists_map_of_discrete X f
  refine ⟨h, hh, fun h' hh' => ?_⟩
  refine NatTrans.ext (funext fun K => SSet.hom_ext fun q =>
    ConcreteCategory.hom_ext _ _ fun z => Subtype.ext ?_)
  refine family_ext_discrete ((h'.app K).app q z).2 ((h.app K).app q z).2 fun i => ?_
  exact SSet.yonedaEquiv.injective (congrArg (fun t : Y ⟶ X.obj i => (t.app K).app q z)
    ((hh' i.as).trans (hh i.as).symm))

/-! ### Diagrams of sets: limits and fixed points -/

/-- For a diagram whose values are sets at every level the homotopy limit is the limit: every
cone comes from exactly one map to it. -/
theorem existsUnique_map_of_cone_of_sets (P : J ⥤ (Fin n → SimplexCategory)ᵒᵖ ⥤ Type u)
    {Y : NUpleSimplicialSpace.{u} n}
    (c : (Functor.const J).obj Y ⟶ P ⋙ (Functor.whiskeringRight _ _ _).obj discrete) :
    ∃! h : Y ⟶ levelwiseHolim (P ⋙ (Functor.whiskeringRight _ _ _).obj discrete),
      ∀ j, h ≫ levelwiseHolim.π _ j = c.app j := by
  obtain ⟨h, hh⟩ := exists_map_of_cone _ c
  refine ⟨h, hh, fun h' hh' => ?_⟩
  refine NatTrans.ext (funext fun K => SSet.hom_ext fun q =>
    ConcreteCategory.hom_ext _ _ fun z => Subtype.ext ?_)
  refine CoherentFamily.ext_of_evalAt (P := (Functor.const J).obj PUnit.{u + 1})
    (V := P.flip.obj K) ((h'.app K).app q z).2 ((h.app K).app q z).2 fun j _ => ?_
  exact SSet.yonedaEquiv.injective (congrArg
    (fun t : Y ⟶ (P ⋙ (Functor.whiskeringRight _ _ _).obj discrete).obj j => (t.app K).app q z)
    ((hh' j).trans (hh j).symm))

/-- The homotopy fixed points of a set are its fixed points: the exchange of two points leaves
none. -/
theorem isEmpty_fixed_points_swap :
    IsEmpty (((levelwiseHolim (actionAsFunctor (Equiv.Perm Bool) Bool ⋙ discrete ⋙
      Functor.const (Fin 0 → SimplexCategory)ᵒᵖ)).obj (op fun i => i.elim0)) _⦋0⦌) := by
  refine ⟨fun φ => ?_⟩
  let X := actionAsFunctor (Equiv.Perm Bool) Bool ⋙ discrete ⋙
    Functor.const (Fin 0 → SimplexCategory)ᵒᵖ
  let x : Bool := ((levelwiseHolim.π X (SingleObj.star _)).app _).app _ φ
  have h := congrArg (fun t => ((t : levelwiseHolim X ⟶ X.obj (SingleObj.star _)).app (op fun i => i.elim0)).app (op ⦋0⦌) φ)
    (π_map_of_hasConstantPaths X (j := SingleObj.star _) (j' := SingleObj.star _)
      (Equiv.swap false true) fun _ => hasConstantPaths_discrete _)
  have h' : Equiv.swap false true x = x := h
  rcases x with _ | _ <;> simp at h'

/-! ### Homotopy invariance -/

/-- **Homotopy invariance**: a map of diagrams of Kan complexes that is a weak equivalence at every
object and multi-index induces one of the homotopy limits, compatible with the projections. -/
theorem exists_isWeakEquivalence_map {X Y : J ⥤ NUpleSimplicialSpace.{u} n} (β : X ⟶ Y)
    (hβ : ∀ j K, IsWeakEquivalence ((β.app j).app K))
    (hX : ∀ j K, SSet.KanComplex ((X.obj j).obj K))
    (hY : ∀ j K, SSet.KanComplex ((Y.obj j).obj K)) :
    ∃ h : levelwiseHolim X ⟶ levelwiseHolim Y,
      (∀ j, h ≫ levelwiseHolim.π Y j = levelwiseHolim.π X j ≫ β.app j) ∧
        ∀ K, IsWeakEquivalence (h.app K) := by
  let b (K : (Fin n → SimplexCategory)ᵒᵖ) :
      X ⋙ (evaluation _ _).obj K ⟶ Y ⋙ (evaluation _ _).obj K :=
    Functor.whiskerRight β ((evaluation _ _).obj K)
  have hb : ∀ {K K' : (Fin n → SimplexCategory)ᵒᵖ} (f : K ⟶ K'),
      Functor.whiskerLeft X ((evaluation _ _).map f) ≫ b K' =
        b K ≫ Functor.whiskerLeft Y ((evaluation _ _).map f) := fun f =>
    NatTrans.ext (funext fun j => (β.app j).naturality f)
  let h : levelwiseHolim X ⟶ levelwiseHolim Y :=
    { app := fun K => coherentNat.postcomp _ (b K)
      naturality := fun K K' f => by
        have h1 := coherentNat.postcomp_comp (F := 𝟙_ (J ⥤ SSet.{u}))
          (Functor.whiskerLeft X ((evaluation _ _).map f)) (b K')
        have h2 := coherentNat.postcomp_comp (F := 𝟙_ (J ⥤ SSet.{u}))
          (b K) (Functor.whiskerLeft Y ((evaluation _ _).map f))
        rw [hb f] at h1
        exact h1.symm.trans h2 }
  refine ⟨h, fun j => ?_, fun K => ?_⟩
  · refine NatTrans.ext (funext fun K => ?_)
    exact coherentNat.postcomp_evalAt (F := 𝟙_ (J ⥤ SSet.{u})) (b K) j PUnit.unit
  · exact FurtherTheorems.TangleHypothesis.isWeakEquivalence_postcomp (𝟙_ (J ⥤ SSet.{u})) (b K)
      (fun j => hβ j K) (fun j => hX j K) fun j => hY j K

/-! ### A shape with an initial object, and constant diagrams -/

/-- When the shape has an initial object the projection to the value there is a weak homotopy
equivalence at every level: the homotopy limit is that value. -/
theorem isWeakEquivalence_π_of_isInitial (X : J ⥤ NUpleSimplicialSpace.{0} n) {c : J}
    (hc : Limits.IsInitial c) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((levelwiseHolim.π X c).app K) :=
  UniversalElement.isWeakEquivalence_evalAt (P := (Functor.const J).obj PUnit.{1})
    { elt := PUnit.unit
      arrow := fun _ => hc.to _
      map_arrow := fun _ => rfl
      arrow_map := fun f => hc.hom_ext _ _ } (X ⋙ (evaluation _ _).obj K)

/-- The points of the homotopy limit of a constant diagram are the maps out of the nerve of the
shape: for the trivial action of a group, the maps out of its classifying space. -/
theorem nonempty_equiv_nerve_hom (W : SSet.{0}) :
    Nonempty (((levelwiseHolim ((Functor.const J).obj
      ((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj W))).obj
        (op fun _ => ⦋0⦌)) _⦋0⦌ ≃ (nerve J ⟶ W)) := by
  have hps : ∀ m, (snd (𝟙_ SSet.{0}) (Δ[m] ⊗ Δ[0]) ≫ fst _ _) ≫ sec m = 𝟙 _ := by
    intro m
    apply CartesianMonoidalCategory.hom_ext
    · exact toUnit_unique _ _
    · apply CartesianMonoidalCategory.hom_ext
      · simp [sec]
      · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have hsp : ∀ m, sec.{0} m ≫ snd _ _ ≫ fst _ _ = 𝟙 _ := fun m => by simp [sec]
  have hc : ∀ φ : CoherentFamily (𝟙_ (J ⥤ SSet.{0})) ((Functor.const J).obj W)
      (SSet.stdSimplex.obj ⦋0⦌), φ.IsCoherent → ∀ (k m : ℕ) (θ : ⦋k⦌ ⟶ ⦋m⦌)
      (σ : ComposableArrows J m), sec k ≫ φ k ((nerve J).map θ.op σ) =
        SSet.stdSimplex.map θ ≫ sec m ≫ φ m σ := by
    intro φ hφ k m θ σ
    have h := hφ k m θ σ
    erw [MonoidalCategory.id_whiskerRight, Category.id_comp, Category.comp_id] at h
    rw [h, ← Category.assoc (SSet.stdSimplex.map θ), map_comp_sec, Category.assoc]
    rfl
  refine ⟨{ toFun := fun φ =>
              { app := fun q => ↾fun (σ : ComposableArrows J q.unop.len) =>
                  SSet.yonedaEquiv (sec q.unop.len ≫ φ.1 q.unop.len σ)
                naturality := fun q q' f => by
                  ext σ
                  refine Eq.trans ?_ (SSet.yonedaEquiv_naturality f.unop _).symm
                  exact congrArg SSet.yonedaEquiv (hc φ.1 φ.2 _ _ f.unop σ) }
            invFun := fun g => ⟨fun m σ =>
                snd _ _ ≫ fst _ _ ≫ SSet.yonedaEquiv.symm (g.app (op ⦋m⦌) σ), fun k m θ σ => ?_⟩
            left_inv := fun φ => Subtype.ext (funext fun m => funext fun σ => ?_)
            right_inv := fun g => ?_ }⟩
  · have hg := congrFun (congrArg (fun t => (ConcreteCategory.hom t : _ → _))
      (g.naturality θ.op)) σ
    show _ ≫ (snd _ _ ≫ fst _ _ ≫
      SSet.yonedaEquiv.symm (g.app (op ⦋k⦌) ((nerve J).map θ.op σ))) ≫ _ = _
    erw [show g.app (op ⦋k⦌) ((nerve J).map θ.op σ) = W.map θ.op (g.app (op ⦋m⦌) σ) from hg,
      ← SSet.yonedaEquiv_symm_naturality_left]
    ext q a
    rfl
  · show snd _ _ ≫ fst _ _ ≫ SSet.yonedaEquiv.symm (SSet.yonedaEquiv (sec m ≫ φ.1 m σ)) = _
    rw [Equiv.symm_apply_apply, ← Category.assoc, ← Category.assoc]
    erw [hps, Category.id_comp]
  · ext q σ
    show SSet.yonedaEquiv (sec q.unop.len ≫ snd _ _ ≫ fst _ _ ≫
      SSet.yonedaEquiv.symm (g.app q σ)) = _
    rw [← Category.assoc, ← Category.assoc]
    erw [Category.assoc (sec _), hsp, Category.id_comp, Equiv.apply_symm_apply]
    rfl

end LevelwiseHolimSanity

end HigherCat
