import Canon.Bridge.Proofs.InfinityCat.PresentableAlgebras.SlotColimits
import Canon.Bridge.Proofs.InfinityCat.PresentableAlgebras.StepOneEdges
import Canon.InfinityCat.AlgebraObjects
import Canon.InfinityCat.PresentablyMonoidal
import Canon.Lemmas.InfinityCat.DeltaCut
import Canon.Lemmas.InfinityCat.SectionKan.InertMaps
import Canon.Lemmas.InfinityCat.SectionKan.Steps

/-!
# The cones of the first step of the construction of free algebras

In a presentably symmetric monoidal infinity-category, and in its underlying monoidal
infinity-category, a section on the semi-inert, respectively cellular, maps that sends inert maps
to coCartesian edges has colimit cones at every object, and the left Kan extension by these sends
the inert maps to the corolla to coCartesian edges (Lurie, *Higher algebra*, Proposition 3.1.3.3
and Example 3.1.3.14).

## Main results

* `InfinityCat.SectionKan.exists_cone_symmetric`,
  `InfinityCat.SectionKan.isCoCartesianEdge_symmetric`
* `InfinityCat.SectionKan.exists_cone_associative`,
  `InfinityCat.SectionKan.isCoCartesianEdge_associative`
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

noncomputable section

namespace InfinityCat.SectionKan

open KanExtension

section Generic

variable {B : Type u} [Category.{0} B] [Countable B] [∀ a a' : B, Countable (a ⟶ a')]
  {W act I : MorphismProperty B} [W.IsMultiplicative] {X : SSet.{u}} {p : X ⟶ nerve B}
  {C : SymmetricMonoidalInfinityCategory.{u}} {top : X ⟶ C.total} {g : nerve B ⟶ NFin.{u}}
  {F : ∀ {a b : B} (f : a ⟶ b), ActiveParts.Factor W act f}

omit [Countable B] [∀ a a' : B, Countable (a ⟶ a')] in
/-- A section with coCartesian inert edges sends the maps to the parts to coCartesian edges. -/
theorem isCoCartesianEdge_toSlot (hI : ∀ {a b : B} (f : a ⟶ b), I (F f).toMid)
    {s : nerve (Sub W) ⟶ X}
    (hs : homVertexEquiv _ X s ∈ cartesianCondition p (nerveMap (subIncl W)) I) {b c : B} {m : ℕ}
    (ρ : Fin m → (b ⟶ c)) (j : Fin m)
    (A : (activeBelow (fun _ ↦ True) W act b).FullSubcategory) :
    IsCoCartesianEdge p (s.app _ (ComposableArrows.mk₁
      ((toSlot (O := fun _ ↦ True) (fun _ ↦ trivial) F ρ j).app A))) := by
  have h : ∀ e : (nerve (Sub W)) _⦋1⦌, I (ComposableArrows.hom ((nerveMap (subIncl W)).app _ e)) →
      IsCoCartesianEdge p (((homVertexEquiv _ X).symm (homVertexEquiv _ X s)).app _ e) := hs
  simp only [Equiv.symm_apply_apply] at h
  exact h _ (hI _)

/-- **Colimit cones at time `1`**, over a base change of a presentably symmetric monoidal
infinity-category. -/
theorem exists_cone_of_isPullback (hC : C.IsPresentablySymmetricMonoidal.{w})
    (sq : IsPullback top p C.proj g) (hI : ∀ {a b : B} (f : a ⟶ b), I (F f).toMid) {c : B}
    (hc : g.app (op ⦋0⦌) (nerveEquiv.symm c) = NFin.pt 1) {z : ActiveParts.Active W act c}
    (hz : IsInitial z)
    (hcells : ∀ b : B, ∃ (m : ℕ) (ρ : Fin m → (b ⟶ c)),
      g.app (op ⦋0⦌) (nerveEquiv.symm b) = NFin.pt m ∧
        (∀ i, g.app _ (nerve.edgeMk (ρ i)).edge = (NFin.rho m i).edge) ∧
          (ActiveParts.split F ρ).IsEquivalence)
    (s : nerve (Sub W) ⟶ X) (hsp : s ≫ p = nerveMap (subIncl W))
    (hs : homVertexEquiv _ X s ∈ cartesianCondition p (nerveMap (subIncl W)) I)
    (q : Stage (fun _ : B ↦ True) W) (hq : ¬ Stage.IsBottom (fun _ : B ↦ True) W q) :
    ∃ G : nerve (Join (Below (Stage.IsBottom (fun _ : B ↦ True) W) q) (Fin 1)) ⟶ X,
      G ≫ p = nerveMap (KanExtension.cone (Stage.IsBottom (fun _ : B ↦ True) W)
        (ComposableArrows.mk₀ q)) ≫
          nerveMap (Stage.proj (fun _ : B ↦ True) W) ∧
        NerveCone.IsColimitOver p G ∧
          nerveMap (Join.inclLeft _ _) ≫ G = nerveMap (CostructuredArrow.proj _ q) ≫ s := by
  obtain ⟨b, t, ht⟩ := q
  obtain rfl : t = 1 := by
    have h : t ≠ 0 := hq
    omega
  obtain ⟨m, ρ, hb, hρ, hsplit⟩ := hcells b
  obtain ⟨G, hGp, hGd, hG⟩ := exists_isColimitOver_stage (O := fun _ : B ↦ True)
    (C.isSymmetricMonoidal.isCoCartesianFibration.of_isPullback sq) (fun _ ↦ trivial) F ρ s hsp
    (fun j A ↦ isCoCartesianEdge_toSlot hI hs ρ j A)
    (hasPreservedColimits_of_isPullback (fun _ ↦ trivial) F hC sq ρ hb hc hρ hsplit hz)
  exact ⟨G, hGp, hG, hGd⟩

omit [Countable B] [∀ a a' : B, Countable (a ⟶ a')] in
/-- **Left Kan extensions send the maps to the cells to coCartesian edges.** -/
theorem isCoCartesianEdge_of_isPullback (sq : IsPullback top p C.proj g)
    (hI : ∀ {a b : B} (f : a ⟶ b), I (F f).toMid) {c : B} {z : ActiveParts.Active W act c}
    (hz : IsInitial z) {b : B} {m : ℕ} (ρ : Fin m → (b ⟶ c))
    (hsplit : (ActiveParts.split F ρ).IsEquivalence)
    (t : nerve (Stage (fun _ : B ↦ True) W) ⟶ X)
    (htp : t ≫ p = nerveMap (Stage.proj (fun _ : B ↦ True) W))
    (ht₀ : homVertexEquiv _ X (nerveMap (Stage.bottom (fun _ : B ↦ True) W) ≫ t) ∈
      cartesianCondition p (nerveMap (subIncl W)) I)
    (htc : ∀ q, ¬ Stage.IsBottom (fun _ : B ↦ True) W q → NerveCone.IsColimitOver p
      (nerveMap (KanExtension.cone (Stage.IsBottom (fun _ : B ↦ True) W)
        (ComposableArrows.mk₀ q)) ≫ t))
    (j : Fin m) :
    IsCoCartesianEdge p ((nerveMap (Stage.top (fun _ : B ↦ True) W) ≫ t).app _
      (ComposableArrows.mk₁ (ρ j))) :=
  isCoCartesianEdge_top_of_isColimitOver (O := fun _ : B ↦ True) (fun _ ↦ trivial) F
    (C.isSymmetricMonoidal.isCoCartesianFibration.of_isPullback sq) ρ hsplit hz t htp
    (fun j A ↦ isCoCartesianEdge_toSlot hI ht₀ ρ j A) htc j

end Generic

section Symmetric

variable {C : SymmetricMonoidalInfinityCategory.{u}}

/-- A symmetric monoidal infinity-category is its own base change. -/
theorem isPullback_proj :
    IsPullback (𝟙 C.total) (C.proj : C.total ⟶ nerve FinPtd.{u}) C.proj (𝟙 (nerve FinPtd.{u})) :=
  IsPullback.of_id_fst

/-- The inert maps to `{*, 1}` are the maps to the points. -/
theorem exists_eq_rho {b : FinPtd.{u}} {f : b ⟶ FinPtd.of 1} (hf : FinPtd.inertMaps f) :
    ∃ j, f = FinPtd.rho b.card j := by
  obtain ⟨j, hj, huniq⟩ := hf (0 : Fin 1)
  refine ⟨j, funext fun i ↦ ?_⟩
  change f i = if i = j then some (0 : Fin 1) else none
  split_ifs with h
  · exact h ▸ hj
  · rcases hi : f i with - | x
    · rfl
    · obtain rfl : x = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact absurd (huniq i hi) h

/-- **Colimit cones at time `1`** in a presentably symmetric monoidal infinity-category. -/
theorem exists_cone_symmetric (hC : C.IsPresentablySymmetricMonoidal.{w})
    (s : nerve (Sub FinPtd.semiInert.{u}) ⟶ C.total)
    (hsp : s ≫ (C.proj : C.total ⟶ nerve FinPtd.{u}) = nerveMap (subIncl FinPtd.semiInert))
    (hs : homVertexEquiv _ C.total s ∈ cartesianCondition (C.proj : C.total ⟶ nerve FinPtd.{u})
      (nerveMap (subIncl FinPtd.semiInert)) FinPtd.inertMaps)
    (q : Stage (fun _ : FinPtd.{u} ↦ True) FinPtd.semiInert)
    (hq : ¬ Stage.IsBottom (fun _ : FinPtd.{u} ↦ True) FinPtd.semiInert q) :
    ∃ G : nerve (Join (Below (Stage.IsBottom (fun _ : FinPtd.{u} ↦ True) FinPtd.semiInert) q)
        (Fin 1)) ⟶ C.total,
      G ≫ (C.proj : C.total ⟶ nerve FinPtd.{u}) = nerveMap (KanExtension.cone (Stage.IsBottom
          (fun _ : FinPtd.{u} ↦ True) FinPtd.semiInert) (ComposableArrows.mk₀ q)) ≫
          nerveMap (Stage.proj (fun _ : FinPtd.{u} ↦ True) FinPtd.semiInert) ∧
        NerveCone.IsColimitOver (C.proj : C.total ⟶ nerve FinPtd.{u}) G ∧
          nerveMap (Join.inclLeft _ _) ≫ G = nerveMap (CostructuredArrow.proj _ q) ≫ s := by
  have : Countable FinPtd.{u} := inferInstanceAs (Countable (ULift ℕ))
  have : ∀ a a' : FinPtd.{u}, Countable (a ⟶ a') := fun a a' ↦
    inferInstanceAs (Countable (Fin a.card → Option (Fin a'.card)))
  obtain ⟨hz⟩ := FinPtd.nonempty_isInitial_active_zero.{u}
  exact exists_cone_of_isPullback (F := fun f ↦ FinPtd.factor f) hC isPullback_proj
    (fun f ↦ FinPtd.inertMaps_toMid f) (c := FinPtd.of 1) rfl hz
    (fun b ↦ ⟨b.card, fun j ↦ FinPtd.rho b.card j, rfl, fun _ ↦ rfl,
      FinPtd.isEquivalence_split b⟩) s hsp hs q hq

/-- **Left Kan extensions in a symmetric monoidal infinity-category send the inert maps to
`{*, 1}` to coCartesian edges.** -/
theorem isCoCartesianEdge_symmetric
    (t : nerve (Stage (fun _ : FinPtd.{u} ↦ True) FinPtd.semiInert) ⟶ C.total)
    (htp : t ≫ (C.proj : C.total ⟶ nerve FinPtd.{u}) =
      nerveMap (Stage.proj (fun _ : FinPtd.{u} ↦ True) FinPtd.semiInert))
    (ht₀ : homVertexEquiv _ C.total
        (nerveMap (Stage.bottom (fun _ : FinPtd.{u} ↦ True) FinPtd.semiInert) ≫ t) ∈
      cartesianCondition (C.proj : C.total ⟶ nerve FinPtd.{u})
        (nerveMap (subIncl FinPtd.semiInert)) FinPtd.inertMaps)
    (htc : ∀ q, ¬ Stage.IsBottom (fun _ : FinPtd.{u} ↦ True) FinPtd.semiInert q →
      NerveCone.IsColimitOver (C.proj : C.total ⟶ nerve FinPtd.{u})
        (nerveMap (KanExtension.cone (Stage.IsBottom (fun _ : FinPtd.{u} ↦ True) FinPtd.semiInert)
          (ComposableArrows.mk₀ q)) ≫ t))
    (b : FinPtd.{u}) (f : b ⟶ FinPtd.of 1) (hf : FinPtd.inertMaps f) :
    IsCoCartesianEdge (C.proj : C.total ⟶ nerve FinPtd.{u})
      ((nerveMap (Stage.top (fun _ : FinPtd.{u} ↦ True) FinPtd.semiInert) ≫ t).app _
        (ComposableArrows.mk₁ f)) := by
  obtain ⟨j, rfl⟩ := exists_eq_rho hf
  obtain ⟨hz⟩ := FinPtd.nonempty_isInitial_active_zero.{u}
  exact isCoCartesianEdge_of_isPullback (F := fun f ↦ FinPtd.factor f) isPullback_proj
    (fun f ↦ FinPtd.inertMaps_toMid f) hz (fun j ↦ FinPtd.rho b.card j)
    (FinPtd.isEquivalence_split b) t htp ht₀ htc j

end Symmetric

section Associative

variable {C : SymmetricMonoidalInfinityCategory.{u}}

/-- The underlying monoidal infinity-category, over the nerve of the opposite of `Δ`. -/
abbrev associativeProj (C : SymmetricMonoidalInfinityCategory.{u}) :
    associativeMonoidalTotal C.proj ⟶ nerve (DeltaN.{u} 1)ᵒᵖ :=
  associativeMonoidal C.proj

/-- The cells of an object of `Δ` are numbered by its length. -/
def cellNumber (b : (DeltaN.{u} 1)ᵒᵖ) : Fin (DeltaN.numCells b.unop.shape) ≃ Fin (Cuts.len b) :=
  (DeltaN.cellEquiv b.unop.shape).symm.trans
    (Equiv.piUnique fun k : Fin 1 ↦ Fin (b.unop.shape k).len)

/-- The cut functor sends the cell arrows to the projections. -/
theorem cut_cell (b : (DeltaN.{u} 1)ᵒᵖ) (i : Fin (DeltaN.numCells b.unop.shape)) :
    (NDelta.cut.{u} 1).app _ (nerve.edgeMk (Cuts.cell b (cellNumber b i))).edge =
      (NFin.rho (DeltaN.numCells b.unop.shape) i).edge := by
  obtain ⟨c, rfl⟩ := (DeltaN.cellEquiv b.unop.shape).surjective i
  refine Eq.trans ?_ (NDelta.cut_cellEdge_edge b.unop.shape c)
  refine congrArg (fun f : b ⟶ Cuts.obj 1 ↦ (NDelta.cut.{u} 1).app _ (nerve.edgeMk f).edge) ?_
  have e : cellNumber b (DeltaN.cellEquiv b.unop.shape c) = c 0 := by
    change ((DeltaN.cellEquiv b.unop.shape).symm (DeltaN.cellEquiv b.unop.shape c)) default = c 0
    rw [Equiv.symm_apply_apply]
    rfl
  rw [e]
  exact (Cuts.cellHom_op b.unop.shape c).symm

/-- The inert maps to `[1]` are the maps to the cells. -/
theorem exists_eq_cell {b : (DeltaN.{u} 1)ᵒᵖ} {f : b ⟶ Cuts.obj 1} (hf : Cuts.inertMaps f) :
    ∃ j, f = Cuts.cell b j := by
  have h₁ : Cuts.app f 1 = Cuts.app f 0 + 1 := Cuts.inertMaps_app_iff.1 hf 1 le_rfl
  refine ⟨⟨Cuts.app f 0, by have := Cuts.app_le f 1; omega⟩, Cuts.hom_ext fun i hi ↦ ?_⟩
  have hi' : i ≤ 1 := hi
  rw [Cuts.app_homMk hi]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hi' with rfl | rfl
  · rfl
  · exact h₁

/-- **Colimit cones at time `1`** in the underlying monoidal infinity-category of a presentably
symmetric monoidal one. -/
theorem exists_cone_associative (hC : C.IsPresentablySymmetricMonoidal.{w})
    (s : nerve (Sub Cuts.cellular.{u}) ⟶ associativeMonoidalTotal C.proj)
    (hsp : s ≫ associativeProj C = nerveMap (subIncl Cuts.cellular))
    (hs : homVertexEquiv _ _ s ∈ cartesianCondition (associativeProj C)
      (nerveMap (subIncl Cuts.cellular)) Cuts.inertMaps)
    (q : Stage (fun _ : (DeltaN.{u} 1)ᵒᵖ ↦ True) Cuts.cellular)
    (hq : ¬ Stage.IsBottom (fun _ : (DeltaN.{u} 1)ᵒᵖ ↦ True) Cuts.cellular q) :
    ∃ G : nerve (Join (Below (Stage.IsBottom (fun _ : (DeltaN.{u} 1)ᵒᵖ ↦ True) Cuts.cellular) q)
        (Fin 1)) ⟶ associativeMonoidalTotal C.proj,
      G ≫ associativeProj C = nerveMap (KanExtension.cone (Stage.IsBottom
          (fun _ : (DeltaN.{u} 1)ᵒᵖ ↦ True) Cuts.cellular) (ComposableArrows.mk₀ q)) ≫
          nerveMap (Stage.proj (fun _ : (DeltaN.{u} 1)ᵒᵖ ↦ True) Cuts.cellular) ∧
        NerveCone.IsColimitOver (associativeProj C) G ∧
          nerveMap (Join.inclLeft _ _) ≫ G = nerveMap (CostructuredArrow.proj _ q) ≫ s := by
  have : Countable SimplexCategory :=
    Function.Injective.countable (f := SimplexCategory.len) fun _ _ h ↦ SimplexCategory.ext h
  have : Countable (DeltaN.{u} 1) :=
    inferInstanceAs (Countable (ULift (Fin 1 → SimplexCategory)))
  have : Countable (DeltaN.{u} 1)ᵒᵖ :=
    Function.Injective.countable (f := Opposite.unop) unop_injective
  have : ∀ x y : (DeltaN.{u} 1)ᵒᵖ, Countable (x ⟶ y) := fun x y ↦ by
    have : ∀ a b : SimplexCategory, Countable (a ⟶ b) := fun a b ↦
      Function.Injective.countable (f := fun φ ↦ ⇑φ.toOrderHom) fun φ ψ h ↦
        SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ h)
    exact Function.Injective.countable (β := ∀ k, (y.unop.shape k ⟶ x.unop.shape k))
      (f := fun φ ↦ φ.unop) Quiver.Hom.unop_inj
  obtain ⟨hz⟩ := Cuts.nonempty_isInitial_active_zero.{u}
  exact exists_cone_of_isPullback (F := fun f ↦ Cuts.factor f) hC
    (IsPullback.of_hasPullback C.proj (NDelta.cut 1))
    (fun f ↦ Cuts.inertMaps_toMid f) (c := Cuts.obj 1) (NDelta.cut_corolla 1) hz
    (fun b ↦ ⟨DeltaN.numCells b.unop.shape, fun i ↦ Cuts.cell b (cellNumber b i),
      NDelta.cut_pt b.unop.shape, cut_cell b,
      isEquivalence_split_comp _ (cellNumber b) (Cuts.cell b) (Cuts.isEquivalence_split b)⟩)
    s hsp hs q hq

/-- **Left Kan extensions in the underlying monoidal infinity-category send the inert maps to
`[1]` to coCartesian edges.** -/
theorem isCoCartesianEdge_associative
    (t : nerve (Stage (fun _ : (DeltaN.{u} 1)ᵒᵖ ↦ True) Cuts.cellular) ⟶
      associativeMonoidalTotal C.proj)
    (htp : t ≫ associativeProj C =
      nerveMap (Stage.proj (fun _ : (DeltaN.{u} 1)ᵒᵖ ↦ True) Cuts.cellular))
    (ht₀ : homVertexEquiv _ _
        (nerveMap (Stage.bottom (fun _ : (DeltaN.{u} 1)ᵒᵖ ↦ True) Cuts.cellular) ≫ t) ∈
      cartesianCondition (associativeProj C) (nerveMap (subIncl Cuts.cellular)) Cuts.inertMaps)
    (htc : ∀ q, ¬ Stage.IsBottom (fun _ : (DeltaN.{u} 1)ᵒᵖ ↦ True) Cuts.cellular q →
      NerveCone.IsColimitOver (associativeProj C)
        (nerveMap (KanExtension.cone
          (Stage.IsBottom (fun _ : (DeltaN.{u} 1)ᵒᵖ ↦ True) Cuts.cellular)
          (ComposableArrows.mk₀ q)) ≫ t))
    (b : (DeltaN.{u} 1)ᵒᵖ) (f : b ⟶ Cuts.obj 1) (hf : Cuts.inertMaps f) :
    IsCoCartesianEdge (associativeProj C)
      ((nerveMap (Stage.top (fun _ : (DeltaN.{u} 1)ᵒᵖ ↦ True) Cuts.cellular) ≫ t).app _
        (ComposableArrows.mk₁ f)) := by
  obtain ⟨j, rfl⟩ := exists_eq_cell hf
  obtain ⟨hz⟩ := Cuts.nonempty_isInitial_active_zero.{u}
  exact isCoCartesianEdge_of_isPullback (F := fun f ↦ Cuts.factor f)
    (IsPullback.of_hasPullback C.proj (NDelta.cut 1)) (fun f ↦ Cuts.inertMaps_toMid f) hz
    (Cuts.cell b) (Cuts.isEquivalence_split b) t htp ht₀ htc j

end Associative

end InfinityCat.SectionKan
