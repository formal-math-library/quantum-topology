import Canon.AlgebraicTopology.Quasicategory.Fundamental

universe u

open CategoryTheory SimplicialCategory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Limits Simplicial

namespace SSet.WideningFatPushout

/-- The inner horn `Λ[2, 1]` is not a quasi-category: a filler of the identity `Λ[2, 1] ⟶ Λ[2, 1]`
along `Λ[2, 1] ⊆ Δ[2]` would send the top simplex of `Δ[2]` to a 2-simplex of the horn that meets
every vertex, and the horn has none.

See more: Barwick, On the algebraic K-theory of higher categories, Definition 2.5.
Catalogue: ht-def-pushout-2. -/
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

/-- The vertex `k` of the horn `Λ[2, 1]`.

See more: Barwick, On the algebraic K-theory of higher categories, Definition 2.5.
Catalogue: ht-def-pushout-2. -/
def hornVertex (k : Fin 3) : (Λ[2, 1] : SSet.{u}) _⦋0⦌ :=
  horn.const 0 1 k _

/-- The edge `0 ⟶ 1` of the horn `Λ[2, 1]`.

See more: Barwick, On the algebraic K-theory of higher categories, Definition 2.5.
Catalogue: ht-def-pushout-2. -/
def hornEdge : Edge (hornVertex.{u} 0) (hornVertex 1) :=
  Edge.mk (horn.edge 2 1 0 1 (by decide) (by decide))
    (Subtype.ext (by ext i; fin_cases i; rfl)) (Subtype.ext (by ext i; fin_cases i; rfl))

/-- The horn `Λ[2, 1]` has no edge from a vertex `1` to a vertex `0`: the edges of `Δ[2]` are
monotone.

See more: Barwick, On the algebraic K-theory of higher categories, Definition 2.5.
Catalogue: ht-def-pushout-2. -/
theorem not_edge_horn {x y : (Λ[2, 1] : SSet.{u}) _⦋0⦌} (hx : (x.1 : Δ[2] _⦋0⦌) 0 = 1)
    (hy : (y.1 : Δ[2] _⦋0⦌) 0 = 0) (e : Edge x y) : False := by
  have h0 : (e.edge.1 : Δ[2] _⦋1⦌) 0 = 1 :=
    (congrArg (fun t : (Λ[2, 1] : SSet.{u}) _⦋0⦌ ↦ (t.1 : Δ[2] _⦋0⦌) 0) e.src_eq).trans hx
  have h1 : (e.edge.1 : Δ[2] _⦋1⦌) 1 = 0 :=
    (congrArg (fun t : (Λ[2, 1] : SSet.{u}) _⦋0⦌ ↦ (t.1 : Δ[2] _⦋0⦌) 0) e.tgt_eq).trans hy
  have hm := (stdSimplex.asOrderHom (e.edge.1 : Δ[2] _⦋1⦌)).monotone
    (show (0 : Fin 2) ≤ 1 by decide)
  have hm' : (e.edge.1 : Δ[2] _⦋1⦌) 0 ≤ (e.edge.1 : Δ[2] _⦋1⦌) 1 := hm
  rw [h0, h1] at hm'
  exact absurd hm' (by decide)

/-- The map `toUnit Y` out of a simplicial set `Y`, when a trivial fibration, gives a vertex
of `Y`.

See more: Barwick, On the algebraic K-theory of higher categories, Definition 2.5.
Catalogue: ht-def-pushout-2. -/
theorem nonempty_of_trivialFibrations {Y : SSet.{u}} (h : trivialFibrations (toUnit Y)) :
    Nonempty ((Δ[0] : SSet.{u}) ⟶ Y) := by
  have := h (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq ((Subcomplex.isInitialBot (X := Δ[0])).to Y)
      (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι (toUnit Y) (toUnit _) :=
    ⟨(Subcomplex.isInitialBot (X := Δ[0])).hom_ext _ _⟩
  exact ⟨sq.lift⟩

/-- A vertex of the mapping space `Map(x, y)` gives an edge from `x` to `y`.

See more: Barwick, On the algebraic K-theory of higher categories, Definition 2.5.
Catalogue: ht-def-pushout-2. -/
theorem edge_of_homSpace (X : SSet.{u}) (x y : X _⦋0⦌)
    (v : (Δ[0] : SSet.{u}) ⟶ X.homSpace x y) : Nonempty (Edge x y) := by
  unfold homSpace at v
  have hv : v ≫ pullback.snd _ _ = 𝟙 _ := stdSimplex.ext₀
  have h' := v ≫= pullback.condition
  rw [← Category.assoc, ← Category.assoc, hv, Category.id_comp] at h'
  obtain ⟨w, hw_def⟩ : ∃ w, w = v ≫ pullback.fst _ _ := ⟨_, rfl⟩
  rw [← hw_def] at h'
  let f : (Δ[1] : SSet.{u}) ⟶ X :=
    lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _ ≫ w) ≫ (ihom.ev Δ[1]).app X
  have key (i : Fin 2) : (const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ f =
      w ≫ lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ (ihom.ev Δ[1]).app X := by
    simp only [f, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Nat.reduceAdd, stdSimplex.obj₀Equiv_symm_apply, comp_lift, Category.comp_id,
        const_comp, NatTrans.comp_app, comp_apply, lift_fst, comp_const]
    · simp only [Category.assoc, lift_snd, Category.comp_id]
      have hΔ : ∀ g : (Δ[0] : SSet.{u}) ⟶ Δ[0], g = 𝟙 _ := fun _ ↦ stdSimplex.ext₀
      rw [← Category.assoc, hΔ (_ ≫ _), Category.id_comp]
  have h0 : w ≫ lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ (ihom.ev Δ[1]).app X =
      const x := by
    have := congrArg (· ≫ fst X X) h'
    simp only [Category.assoc] at this
    exact this
  have h1 : w ≫ lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ (ihom.ev Δ[1]).app X =
      const y := by
    have := congrArg (· ≫ snd X X) h'
    simp only [Category.assoc] at this
    exact this
  refine ⟨Edge.mk (yonedaEquiv f) ?_ ?_⟩
  · apply yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm (n := 0), Equiv.symm_apply_apply,
      stdSimplex.δ_one_eq_const, key, yonedaEquiv_symm_zero]
    exact h0
  · apply yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm (n := 0), Equiv.symm_apply_apply,
      stdSimplex.δ_zero_eq_const, key, yonedaEquiv_symm_zero]
    exact h1

/-- Given a constant diagram `p` at `a` and an edge `a ⟶ b`, there is a cocone on `p` whose
apex is `b`.

See more: Barwick, On the algebraic K-theory of higher categories, Definition 2.5.
Catalogue: ht-def-pushout-2. -/
theorem exists_cocone {K X : SSet.{u}} (p : K ⟶ X) {a b : X _⦋0⦌} (hp : p = const a)
    (e : Edge a b) : ∃ c : (coconeSpace p) _⦋0⦌, coconeApex c = b := by
  have curry_eHomWhiskerRight : ∀ {A A' W B : SSet.{u}} (f : A' ⟶ A) (k : A ⊗ W ⟶ B),
      curry k ≫ eHomWhiskerRight SSet f B = curry (f ▷ W ≫ k) := by
    intro A A' W B f k
    ext n x
    apply Functor.functorHom_ext
    intro m g
    ext y
    rfl
  have toEHom_eq : ∀ B : SSet.{u}, B.toEHomStdSimplexZero = curry (snd _ _) := by
    intro B
    ext n x
    rfl
  have curry_const_eq : ∀ {M : SSet.{u}} (m : M _⦋0⦌),
      (curry (const m : (Δ[0] : SSet.{u}) ⊗ Δ[0] ⟶ M) : (Δ[0] : SSet.{u}) ⟶ sHom Δ[0] M) =
        const m ≫ M.toEHomStdSimplexZero := by
    intro M m
    rw [toEHom_eq]
    erw [← curry_natural_left]
    rw [whiskerLeft_snd, comp_const]
  have curry_comp_evVertex : ∀ {M : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ M) (i : Fin 2),
      (curry (fst _ _ ≫ f) : (Δ[0] : SSet.{u}) ⟶ (ihom Δ[1]).obj M) ≫ M.evVertex i =
        curry (const (f.app _ (stdSimplex.obj₀Equiv.symm i))) := by
    intro M f i
    erw [curry_eHomWhiskerRight]
    congr 1
    rw [← Category.assoc, whiskerRight_fst, Category.assoc]
    have : (const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ f =
        const (f.app _ (stdSimplex.obj₀Equiv.symm i)) := const_comp _ _
    rw [this, comp_const]
  subst hp
  let f : (Δ[1] : SSet.{u}) ⟶ X := yonedaEquiv.symm e.edge
  have hf : e.edge = yonedaEquiv f := (Equiv.apply_symm_apply _ _).symm
  have h0 : f.app _ (stdSimplex.obj₀Equiv.symm 0) = a := by
    rw [← e.src_eq, hf, ← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const]; rfl
  have h1 : f.app _ (stdSimplex.obj₀Equiv.symm 1) = b := by
    rw [← e.tgt_eq, hf, ← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const]; rfl
  let w : (Δ[0] : SSet.{u}) ⟶ (ihom Δ[1]).obj X := curry (fst _ _ ≫ f)
  let ℓ : (Δ[0] : SSet.{u}) ⟶ (ihom K).obj (sHom Δ[1] X) := curry (snd K Δ[0] ≫ w)
  have hev (i : Fin 2) : ℓ ≫ (ihom K).map (X.evVertex i) =
      curry (snd K Δ[0] ≫ const (f.app _ (stdSimplex.obj₀Equiv.symm i)) ≫
        X.toEHomStdSimplexZero) := by
    erw [← curry_natural_right]
    congr 1
    erw [Category.assoc, curry_comp_evVertex f i]
    rw [curry_const_eq]
  refine ⟨yonedaEquiv (pullback.lift ℓ (const b) ?_), ?_⟩
  · apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, lift_fst, comp_const]
      rw [hev, h0]
      erw [← yonedaEquiv_symm_zero (diagramVertex _)]
      rw [diagramVertex, Equiv.symm_apply_apply, ← Category.assoc, ← Category.assoc, comp_const,
        comp_const]
    · simp only [Category.assoc, lift_snd]
      rw [hev, h1]
      erw [← curry_natural_left]
      rw [whiskerLeft_snd_assoc]
  · rw [coconeApex, ← yonedaEquiv_comp, pullback.lift_snd, ← yonedaEquiv_symm_zero,
      Equiv.apply_symm_apply]

/-- The witness of the width, a value of the declaration at a simplicial set that the source
excludes: `Λ[2, 1]` is no ∞-category (`not_quasicategory_horn`), and under the constant span at
the vertex `0`, a cocone `c` with apex `1` is evaluated by
`SSet.IsFatPushout`: it is not a pushout square. The value is a negative one: no pushout square in a
simplicial
set that is no ∞-category is shown here.
See more: Barwick, On the algebraic K-theory of higher categories, Definition 2.5.
Catalogue: ht-def-pushout-2. -/
theorem not_isFatPushout_horn :
    (∃ c : (coconeSpace (const (hornVertex 0) : (Λ[2, 0] : SSet.{u}) ⟶ Λ[2, 1])) _⦋0⦌,
      coconeApex c = hornVertex 1 ∧ ¬ IsFatPushout c) ∧
        ¬ (Λ[2, 1] : SSet.{u}).Quasicategory := by
  refine ⟨?_, not_quasicategory_horn⟩
  obtain ⟨c, hc⟩ := exists_cocone
    (const (hornVertex 0) : (Λ[2, 0] : SSet.{u}) ⟶ Λ[2, 1]) rfl hornEdge
  obtain ⟨c₀, hc₀⟩ := exists_cocone
    (const (hornVertex 0) : (Λ[2, 0] : SSet.{u}) ⟶ Λ[2, 1]) rfl (Edge.id _)
  refine ⟨c, hc, fun h ↦ ?_⟩
  obtain ⟨v⟩ := nonempty_of_trivialFibrations (h c₀)
  obtain ⟨e⟩ := edge_of_homSpace _ _ _ v
  have e' : Edge (coconeApex c) (coconeApex c₀) := e.map (pullback.snd _ _)
  rw [hc, hc₀] at e'
  exact not_edge_horn rfl rfl e'

end SSet.WideningFatPushout
