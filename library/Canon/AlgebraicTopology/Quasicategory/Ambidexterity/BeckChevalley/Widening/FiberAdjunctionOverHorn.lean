import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.BeckChevalley

universe u

namespace SSet.FiberAdjunctionHornExample

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial

/-- The identity of a simplicial set is an inner fibration.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 4.1.1.

Catalogue: ht-not-adjunction-between-pushforward-and-pullback-functors-f-f-of. -/
scoped instance innerFibration_id (X : SSet.{u}) : InnerFibration (𝟙 X) :=
  ⟨innerFibrations.id_mem X⟩

variable {X : SSet.{u}}

/-- The map `Δ¹ ⟶ X` of an edge `a ⟶ b` sends `0` to `a`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 4.1.1.

Catalogue: ht-not-adjunction-between-pushforward-and-pullback-functors-f-f-of. -/
theorem edge_app_zero {a b : X _⦋0⦌} (e : Edge a b) :
    (yonedaEquiv.symm e.edge).app _ (stdSimplex.obj₀Equiv.symm 0) = a := by
  obtain ⟨f, hf⟩ : ∃ f, e.edge = yonedaEquiv f := ⟨_, (Equiv.apply_symm_apply _ _).symm⟩
  rw [hf, Equiv.symm_apply_apply, ← e.src_eq, hf, ← stdSimplex.yonedaEquiv_δ_comp,
    stdSimplex.δ_one_eq_const]
  rfl

/-- The map `Δ¹ ⟶ X` of an edge `a ⟶ b` sends `1` to `b`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 4.1.1.

Catalogue: ht-not-adjunction-between-pushforward-and-pullback-functors-f-f-of. -/
theorem edge_app_one {a b : X _⦋0⦌} (e : Edge a b) :
    (yonedaEquiv.symm e.edge).app _ (stdSimplex.obj₀Equiv.symm 1) = b := by
  obtain ⟨f, hf⟩ : ∃ f, e.edge = yonedaEquiv f := ⟨_, (Equiv.apply_symm_apply _ _).symm⟩
  rw [hf, Equiv.symm_apply_apply, ← e.tgt_eq, hf, ← stdSimplex.yonedaEquiv_δ_comp,
    stdSimplex.δ_zero_eq_const]
  rfl

/-- The inclusion of a fiber of the identity `𝟙 X` over `x` is the constant map at `x`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 4.1.1.

Catalogue: ht-not-adjunction-between-pushforward-and-pullback-functors-f-f-of. -/
theorem fst_id (x : X _⦋0⦌) : pullback.fst (𝟙 X) (const (X := Δ[0]) x) = const x := by
  have h := pullback.condition (f := 𝟙 X) (g := const (X := Δ[0]) x)
  rwa [Category.comp_id, comp_const] at h

/-- Two maps into a fiber of the identity `𝟙 X` are equal: the fiber is a point.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 4.1.1.

Catalogue: ht-not-adjunction-between-pushforward-and-pullback-functors-f-f-of. -/
theorem fiber_id_hom_ext {Z : SSet.{u}} (x : X _⦋0⦌) (a b : Z ⟶ fiber (𝟙 X) x) : a = b :=
  pullback.hom_ext (by rw [fst_id, comp_const, comp_const])
    (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- The homotopy category of a mapping space into a fiber of the identity is thin:
every simplex of the mapping space is the same, so are all edges, and every morphism is the
class of an edge.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 4.1.1.

Catalogue: ht-not-adjunction-between-pushforward-and-pullback-functors-f-f-of. -/
theorem thin (A : SSet.{u}) (x : X _⦋0⦌)
    {a b : ((truncation 2).obj ((ihom A).obj (fiber (𝟙 X) x))).HomotopyCategory}
    (f g : a ⟶ b) : f = g := by
  have hs (n : ℕ) (s t : ((ihom A).obj (fiber (𝟙 X) x)) _⦋n⦌) : s = t :=
    yonedaEquiv.symm.injective (uncurry_injective (fiber_id_hom_ext x _ _))
  let W : MorphismProperty ((truncation 2).obj ((ihom A).obj (fiber (𝟙 X) x))).HomotopyCategory :=
    fun a b f => ∃ e : Truncated.Edge a.as.as b.as.as, f = Truncated.HomotopyCategory.homMk e
  have : W.IsMultiplicative :=
    { id_mem := fun a =>
        ⟨Truncated.Edge.id a.as.as, (Truncated.HomotopyCategory.homMk_id _).symm⟩
      comp_mem := by
        rintro a' _ c' _ _ ⟨e₁, rfl⟩ ⟨e₂, rfl⟩
        let e₃ : Truncated.Edge a'.as.as c'.as.as :=
          { edge := e₁.edge, src_eq := e₁.src_eq, tgt_eq := hs 0 _ _ }
        exact ⟨e₃, Truncated.HomotopyCategory.homMk_comp_homMk
          { simplex := ((ihom A).obj (fiber (𝟙 X) x)).σ 0
              (show ((ihom A).obj (fiber (𝟙 X) x)) _⦋1⦌ from e₁.edge)
            d₂ := hs 1 _ _
            d₀ := hs 1 _ _
            d₁ := hs 1 _ _ }⟩ }
  have hW : W = ⊤ := Truncated.HomotopyCategory.morphismProperty_eq_top fun e => ⟨e, rfl⟩
  obtain ⟨e, rfl⟩ : W f := hW ▸ trivial
  obtain ⟨e', rfl⟩ : W g := hW ▸ trivial
  rw [Truncated.Edge.ext (hs 1 e.edge e'.edge)]

/-- The hom-categories of the bicategory of quasi-categories.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 4.1.1.

Catalogue: ht-not-adjunction-between-pushforward-and-pullback-functors-f-f-of. -/
local instance homCategoryQCat (a b : SSet.QCat.{u}) : Category (a ⟶ b) :=
  Bicategory.homCategory a b

/-- Two 2-cells of quasi-categories between maps into a fiber of the identity are equal.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 4.1.1.

Catalogue: ht-not-adjunction-between-pushforward-and-pullback-functors-f-f-of. -/
theorem twoCell_eq {A : SSet.QCat.{u}} (x : X _⦋0⦌) {f g : A ⟶ fiberQCat (𝟙 X) x}
    (α β : f ⟶ g) : α = β :=
  CatEnrichedOrdinary.Hom.ext _ _ (thin A.obj x _ _)

/-- The map between the fibers (points) of the identity `𝟙 X` over `x` and over `y`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 4.1.1.
Catalogue: ht-not-adjunction-between-pushforward-and-pullback-functors-f-f-of. -/
noncomputable def fiberMap (x y : X _⦋0⦌) : fiber (𝟙 X) x ⟶ fiber (𝟙 X) y :=
  pullback.lift (pullback.snd _ _ ≫ const y) (pullback.snd _ _) (by rw [Category.comp_id])

/-- The map `fiberMap x y` as a 1-cell of quasi-categories.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 4.1.1.
Catalogue: ht-not-adjunction-between-pushforward-and-pullback-functors-f-f-of. -/
noncomputable def fiberMapQ (x y : X _⦋0⦌) : fiberQCat (𝟙 X) x ⟶ fiberQCat (𝟙 X) y :=
  ObjectProperty.homMk (fiberMap x y)

/-- Going to a fiber of the identity and back is the identity 1-cell.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 4.1.1.

Catalogue: ht-not-adjunction-between-pushforward-and-pullback-functors-f-f-of. -/
theorem fiberMapQ_comp (x y : X _⦋0⦌) : fiberMapQ x y ≫ fiberMapQ y x = 𝟙 _ :=
  ObjectProperty.hom_ext _ (fiber_id_hom_ext _ _ _)

/-- The adjunction `f_! ⊣ f^*` between the fibers (points) of the identity: the unit and the
counit are identities, and the triangle identities hold since 2-cells into a point are unique.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 4.1.1.
Catalogue: ht-not-adjunction-between-pushforward-and-pullback-functors-f-f-of. -/
noncomputable def fiberAdj (x y : X _⦋0⦌) :
    Bicategory.Adjunction (fiberMapQ x y) (fiberMapQ y x) where
  unit := eqToHom (fiberMapQ_comp x y).symm
  counit := eqToHom (fiberMapQ_comp y x)
  left_triangle := twoCell_eq y _ _
  right_triangle := twoCell_eq x _ _

/-- The transport over `f` for the identity `𝟙 X`: the edge `f`, constant along the
fiber.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 4.1.1.

Catalogue: ht-not-adjunction-between-pushforward-and-pullback-functors-f-f-of. -/
noncomputable abbrev transport {x y : X _⦋0⦌} (f : Edge x y) (z : X _⦋0⦌) :
    fiber (𝟙 X) z ⊗ Δ[1] ⟶ X :=
  snd _ _ ≫ yonedaEquiv.symm f.edge

/-- The transport starts at the constant map at `x`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 4.1.1.

Catalogue: ht-not-adjunction-between-pushforward-and-pullback-functors-f-f-of. -/
theorem transport_zero {x y : X _⦋0⦌} (f : Edge x y) (z : X _⦋0⦌) :
    lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ transport f z = const x := by
  rw [transport, ← Category.assoc, lift_snd, const_comp, edge_app_zero]

/-- The transport ends at the constant map at `y`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 4.1.1.

Catalogue: ht-not-adjunction-between-pushforward-and-pullback-functors-f-f-of. -/
theorem transport_one {x y : X _⦋0⦌} (f : Edge x y) (z : X _⦋0⦌) :
    lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ transport f z = const y := by
  rw [transport, ← Category.assoc, lift_snd, const_comp, edge_app_one]

/-- Every edge is coCartesian for the identity map: the lifts are the given simplices.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 4.1.1.

Catalogue: ht-not-adjunction-between-pushforward-and-pullback-functors-f-f-of. -/
theorem isCocartesianEdge_id (e : X _⦋1⦌) : IsCocartesianEdge (𝟙 X) e := by
  intro n σ τ _ sq
  exact ⟨⟨{ l := τ, fac_left := by simpa only [Category.comp_id] using sq.w.symm }⟩⟩

/-- Every edge is Cartesian for the identity map: the lifts are the given simplices.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 4.1.1.

Catalogue: ht-not-adjunction-between-pushforward-and-pullback-functors-f-f-of. -/
theorem isCartesianEdge_id (e : X _⦋1⦌) : IsCartesianEdge (𝟙 X) e := by
  intro n σ τ _ sq
  exact ⟨⟨{ l := τ, fac_left := by simpa only [Category.comp_id] using sq.w.symm }⟩⟩

/-- The pushforward–pullback adjunction of the identity `𝟙 X` over any edge `f : x ⟶ y` of any
simplicial set `X`: the fibers are points, `f_!` and `f^*` the maps between them, both
transports the edge `f`, unit and counit identities. No condition on `X` is used.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 4.1.1.
Catalogue: ht-not-adjunction-between-pushforward-and-pullback-functors-f-f-of. -/
noncomputable def idFiberAdjunction {x y : X _⦋0⦌} (f : Edge x y) : FiberAdjunction (𝟙 X) f where
  push := fiberMapQ x y
  pull := fiberMapQ y x
  pushHomotopy := transport f x
  pushHomotopy_over := Category.comp_id _
  pushHomotopy_zero := by rw [transport_zero, fst_id]
  pushHomotopy_one := by
    rw [transport_one, fst_id, comp_const]
  pushHomotopy_cocartesian _ := isCocartesianEdge_id _
  pullHomotopy := transport f y
  pullHomotopy_over := Category.comp_id _
  pullHomotopy_zero := by
    rw [transport_zero, fst_id, comp_const]
  pullHomotopy_one := by rw [transport_one, fst_id]
  pullHomotopy_cartesian _ := isCartesianEdge_id _
  adj := fiberAdj x y
  unit_transport := by
    have h₀ : lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ transport f x =
        pullback.fst (𝟙 X) (const (X := Δ[0]) x) := by rw [transport_zero, fst_id]
    have h₁ : lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ transport f x =
        fiberMap x y ≫ pullback.fst (𝟙 X) (const (X := Δ[0]) y) := by
      rw [transport_one, fst_id, comp_const]
    have h₀' : lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ transport f y =
        fiberMap y x ≫ pullback.fst (𝟙 X) (const (X := Δ[0]) x) := by
      rw [transport_zero, fst_id, comp_const]
    have h₁' : lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ transport f y =
        pullback.fst (𝟙 X) (const (X := Δ[0]) y) := by rw [transport_one, fst_id]
    obtain ⟨P, hP⟩ := exists_isHomotopyClass (𝟙 _) (fiberMapQ x y) _ _ _
      (overEdgeLift_zero _ _ _ (Category.comp_id _) _ h₀)
      (overEdgeLift_one _ _ _ (Category.comp_id _) _ h₁)
    obtain ⟨Q, hQ⟩ := exists_isHomotopyClass (fiberMapQ y x) (𝟙 _) _ _ _
      (overEdgeLift_zero _ _ _ (Category.comp_id _) _ h₀')
      (overEdgeLift_one _ _ _ (Category.comp_id _) _ h₁')
    refine ⟨P, Q, hP, hQ, hP.eq ?_⟩
    have hu : ((fiberAdj x y).unit).base =
        eqToHom (congrArg CatEnrichedOrdinary.homEquiv (fiberMapQ_comp x y).symm) :=
      base_eqToHom (fiberMapQ_comp x y).symm
    have hw : transport f x = fiberMap x y ▷ Δ[1] ≫ transport f y := by
      rw [transport, transport, ← Category.assoc, whiskerRight_snd]
    rw [hu, overEdgeLift_whisker _ _ (fiberMap x y) _ (Category.comp_id _) _
      (Category.comp_id _) hw]
    erw [eqToHom_map]
    exact (hQ.hoPre _).eqToHom_comp _

/-- The edge `0 ⟶ 1` of the inner horn `Λ[2, 1]`, as a simplex.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 4.1.1.
Catalogue: ht-not-adjunction-between-pushforward-and-pullback-functors-f-f-of. -/
noncomputable abbrev hornSimplex : (Λ[2, 1] : SSet.{u}) _⦋1⦌ :=
  horn.edge 2 1 0 1 (by decide) (by decide)

/-- The edge `0 ⟶ 1` of the inner horn `Λ[2, 1]`, between its two end vertices.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 4.1.1.
Catalogue: ht-not-adjunction-between-pushforward-and-pullback-functors-f-f-of. -/
noncomputable def hornEdge :
    Edge ((Λ[2, 1] : SSet.{u}).δ 1 hornSimplex) ((Λ[2, 1] : SSet.{u}).δ 0 hornSimplex) where
  edge := hornSimplex
  src_eq := rfl
  tgt_eq := rfl

/-- The inner horn `Λ[2, 1]` is not a quasi-category: the identity of `Λ[2, 1]` would extend to
`Δ[2]`, and the image of the top simplex would have all three vertices, so it would be the top
simplex, which the horn does not hold.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 4.1.1.
Catalogue: ht-not-adjunction-between-pushforward-and-pullback-functors-f-f-of. -/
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

/-- The instance: the pushforward–pullback adjunction of the identity of the inner horn
`Λ[2, 1]` over its edge `0 ⟶ 1`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 4.1.1.
Catalogue: ht-not-adjunction-between-pushforward-and-pullback-functors-f-f-of. -/
noncomputable def hornFiberAdjunction : FiberAdjunction (𝟙 (Λ[2, 1] : SSet.{u})) hornEdge :=
  idFiberAdjunction hornEdge

/-- The witness of the width: `SSet.FiberAdjunction` is inhabited (`Nonempty`) for the identity of
`Λ[2, 1]` over the
edge `0 ⟶ 1` (`hornFiberAdjunction`), while the base `Λ[2, 1]` is not a quasi-category, so it is
not the ∞-category that Notation 4.1.1 assumes. The identity stays Cartesian and coCartesian on
every edge, so the base is the one clause that fails.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 4.1.1.
Catalogue: ht-not-adjunction-between-pushforward-and-pullback-functors-f-f-of. -/
theorem fiberAdjunction_horn_not_quasicategory :
    Nonempty (FiberAdjunction (𝟙 (Λ[2, 1] : SSet.{u})) hornEdge) ∧
      ¬ (Λ[2, 1] : SSet.{u}).Quasicategory ∧
      ∀ e : (Λ[2, 1] : SSet.{u}) _⦋1⦌,
        IsCartesianEdge (𝟙 _) e ∧ IsCocartesianEdge (𝟙 _) e :=
  ⟨⟨hornFiberAdjunction⟩, not_quasicategory_horn,
    fun e => ⟨isCartesianEdge_id e, isCocartesianEdge_id e⟩⟩

/-- The edge is not degenerate: its two end vertices, `0` and `1`, differ.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 4.1.1.
Catalogue: ht-not-adjunction-between-pushforward-and-pullback-functors-f-f-of. -/
theorem hornEdge_ends_ne :
    (Λ[2, 1] : SSet.{u}).δ 1 (hornSimplex.{u}) ≠ (Λ[2, 1] : SSet.{u}).δ 0 hornSimplex := by
  intro h
  have := congrArg (fun t : (Λ[2, 1] : SSet.{u}) _⦋0⦌ => (t.1 : Δ[2] _⦋0⦌) 0) h
  exact absurd this (by decide)

end SSet.FiberAdjunctionHornExample
