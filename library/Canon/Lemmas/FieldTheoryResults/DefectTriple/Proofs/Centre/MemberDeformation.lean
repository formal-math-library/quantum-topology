/-
The square of two forgettings on fine arrows out of one object.
-/
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Proofs.Centre.MemberHomotopy

/-!
# The square of two forgettings

On the fine arrows out of an object that use only the members in `A ∪ B`, forgetting the members
outside `A` and then those outside `B` gives a square of self-maps whose first corner is the
identity, whose other corners lie in the parts on `A` and on `B`, and whose edges are inert and
jointly keep every member (compare Lurie, *Higher algebra*, Lemma 3.1.3.4).

## Main results

* `FieldTheoryResults.DefectTriple.MemberDeformation.exists_memberSquare`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat

noncomputable section

namespace FieldTheoryResults.DefectTriple.MemberDeformation

attribute [local instance 2000] Preorder.smallCategory

open ArrowLabels MemberIndex MemberForget MemberHomotopy MemberSquare

/-- The square. -/
abbrev Sq : SSet.{u} := (Δ[1] : SSet.{u}) ⊗ Δ[1]

/-- A vertex of a square, as a map. -/
abbrev atCorner (a : Fin 2 × Fin 2) (Z : SSet.{u}) : Z ⟶ Sq.{u} ⊗ Z :=
  lift (SSet.const (unitSquareVertex a.1 a.2)) (𝟙 Z)

/-- The edge of the square at a vertex of the parameters. -/
abbrev sideAt {a b : Fin 2 × Fin 2} (h : a ≤ b) {Z : SSet.{u}} (z : Z _⦋0⦌) :
    (Sq.{u} ⊗ Z) _⦋1⦌ :=
  ((sideEdge h).edge, Z.σ 0 z)

/-- A functor on the square through three given sides. -/
theorem exists_sides_eq (Ψ : Fin 2 × Fin 2 ⥤ FinPtd.{u}) {x y z w : FinPtd.{u}} (f : x ⟶ y)
    (g : x ⟶ z) (h : y ⟶ w) (hf : ComposableArrows.mk₁ (top Ψ) = ComposableArrows.mk₁ f)
    (hg : ComposableArrows.mk₁ (down Ψ) = ComposableArrows.mk₁ g)
    (hh : ComposableArrows.mk₁ (rightSide Ψ) = ComposableArrows.mk₁ h)
    (P : ∀ {x y z w : FinPtd.{u}}, (x ⟶ y) → (x ⟶ z) → (y ⟶ w) → Prop) (hP : P f g h) :
    P (top Ψ) (down Ψ) (rightSide Ψ) := by
  obtain rfl : Ψ.obj (0, 0) = x := congrArg (fun c : ComposableArrows FinPtd.{u} 1 => c.obj 0) hf
  obtain rfl : Ψ.obj (1, 0) = y := congrArg (fun c : ComposableArrows FinPtd.{u} 1 => c.obj 1) hf
  obtain rfl : Ψ.obj (0, 1) = z := congrArg (fun c : ComposableArrows FinPtd.{u} 1 => c.obj 1) hg
  obtain rfl : Ψ.obj (1, 1) = w := congrArg (fun c : ComposableArrows FinPtd.{u} 1 => c.obj 1) hh
  obtain rfl : top Ψ = f :=
    eq_of_heq (congr_arg_heq (fun c : ComposableArrows FinPtd.{u} 1 => c.hom) hf)
  obtain rfl : down Ψ = g :=
    eq_of_heq (congr_arg_heq (fun c : ComposableArrows FinPtd.{u} 1 => c.hom) hg)
  obtain rfl : rightSide Ψ = h :=
    eq_of_heq (congr_arg_heq (fun c : ComposableArrows FinPtd.{u} 1 => c.hom) hh)
  exact hP

/-- A square of inert maps covers when each member survives a first side and the diagonal exactly
when both. -/
def IsCovering {x y z w : FinPtd.{u}} (f : x ⟶ y) (g : x ⟶ z) (h : y ⟶ w) : Prop :=
  (FinPtd.IsInert f ∧ FinPtd.IsInert g ∧ FinPtd.IsInert h) ∧
    (∀ i, f i ≠ none ∨ g i ≠ none) ∧
      ∀ i, (f ≫ h) i ≠ none ↔ f i ≠ none ∧ g i ≠ none

/-! ### Two homotopies give a square -/

section Compose

variable {Z : SSet.{u}} (HA HB : Z ⊗ Δ[1] ⟶ Z)

/-- The square of two homotopies of a map to itself. -/
def composeSquare : Sq.{u} ⊗ Z ⟶ Z :=
  lift (lift (snd _ _) (fst _ _ ≫ fst _ _) ≫ HA) (fst _ _ ≫ snd _ _) ≫ HB

variable {HA HB}

/-- A homotopy from the identity fixes the points at the start. -/
theorem app_eq_self {H : Z ⊗ Δ[1] ⟶ Z} (hH : ι₀ ≫ H = 𝟙 _) {d : SimplexCategoryᵒᵖ} (y : Z.obj d)
    (s : (Δ[1] : SSet.{u}).obj d) (hs : ∀ l, stdSimplex.asOrderHom s l = 0) :
    H.app d (y, s) = y := by
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app hH d) y :)
  exact congrArg (H.app d) (Prod.ext rfl (SSet.stdSimplex.ext _ _ hs))

/-- The end of a homotopy. -/
theorem ι₁_app_eq (H : Z ⊗ Δ[1] ⟶ Z) {d : SimplexCategoryᵒᵖ} (y : Z.obj d)
    (s : (Δ[1] : SSet.{u}).obj d) (hs : ∀ l, stdSimplex.asOrderHom s l = 1) :
    (ι₁ ≫ H).app d y = H.app d (y, s) :=
  congrArg (H.app d) (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun l => (hs l).symm))

/-- The first corner is the identity. -/
theorem atCorner_composeSquare (hA : ι₀ ≫ HA = 𝟙 _) (hB : ι₀ ≫ HB = 𝟙 _) :
    atCorner (0, 0) Z ≫ composeSquare HA HB = 𝟙 _ := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_
  exact (app_eq_self hB _ _ fun _ => rfl).trans (app_eq_self hA y _ fun _ => rfl)

/-- The top side is the first homotopy. -/
theorem composeSquare_top (hB : ι₀ ≫ HB = 𝟙 _) (y : Z _⦋0⦌) :
    (composeSquare HA HB).app _ (sideAt (a := (0, 0)) (b := (1, 0)) (by decide) y) =
      (componentEdge HA rfl rfl y).edge := by
  refine (app_eq_self hB _ _ fun l => by fin_cases l <;> rfl).trans ?_
  exact congrArg (HA.app _) (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))

/-- The left side is the second homotopy. -/
theorem composeSquare_down (hA : ι₀ ≫ HA = 𝟙 _) (y : Z _⦋0⦌) :
    (composeSquare HA HB).app _ (sideAt (a := (0, 0)) (b := (0, 1)) (by decide) y) =
      (componentEdge HB rfl rfl y).edge := by
  refine congrArg (HB.app _) (Prod.ext
    (app_eq_self hA _ _ fun l => by fin_cases l <;> rfl) ?_)
  exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl

/-- The right side is the second homotopy at the end of the first. -/
theorem composeSquare_right (y : Z _⦋0⦌) :
    (composeSquare HA HB).app _ (sideAt (a := (1, 0)) (b := (1, 1)) (by decide) y) =
      (componentEdge HB rfl rfl ((ι₁ ≫ HA).app _ y)).edge := by
  refine congrArg (HB.app _) (Prod.ext ?_ ?_)
  · exact ((σ_naturality_apply (ι₁ ≫ HA) 0 y).symm.trans
      (ι₁_app_eq HA _ _ fun l => by fin_cases l <;> rfl)).symm
  · exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl

/-- The vertices of the square. -/
theorem map_const_pair {d : SimplexCategoryᵒᵖ} (z : (Sq.{u} ⊗ Z).obj d)
    (l : Fin (d.unop.len + 1)) :
    (Sq.{u} ⊗ Z).map (SimplexCategory.const ⦋0⦌ d.unop l).op z =
      ((stdSimplex.obj₀Equiv.symm (CoherentNerve.squareVertices z.1 l).1,
        stdSimplex.obj₀Equiv.symm (CoherentNerve.squareVertices z.1 l).2),
        Z.map (SimplexCategory.const ⦋0⦌ d.unop l).op z.2) :=
  Prod.ext (Prod.ext (SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl)
    (SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl)) rfl

theorem composeSquare_map_const {d : SimplexCategoryᵒᵖ} (z : (Sq.{u} ⊗ Z).obj d)
    (l : Fin (d.unop.len + 1)) :
    (composeSquare HA HB).app (op ⦋0⦌)
        ((Sq.{u} ⊗ Z).map (SimplexCategory.const ⦋0⦌ d.unop l).op z) =
      HB.app _ (HA.app _ (Z.map (SimplexCategory.const ⦋0⦌ d.unop l).op z.2,
          stdSimplex.obj₀Equiv.symm (CoherentNerve.squareVertices z.1 l).1),
        stdSimplex.obj₀Equiv.symm (CoherentNerve.squareVertices z.1 l).2) :=
  congrArg (fun w => (composeSquare HA HB).app (op ⦋0⦌) w) (map_const_pair z l)

end Compose

/-- **The sides of a square are coCartesian** when the two first sides and the one from the upper
right corner are. -/
theorem isCoCartesianEdge_sideAt {Z E S : SSet.{u}} {p : E ⟶ S} [Quasicategory S]
    (hp : InnerFibration p) (G : Sq.{u} ⊗ Z ⟶ E) (y : Z _⦋0⦌)
    (hT : IsCoCartesianEdge p (G.app _ (sideAt (a := (0, 0)) (b := (1, 0)) (by decide) y)))
    (hD : IsCoCartesianEdge p (G.app _ (sideAt (a := (0, 0)) (b := (0, 1)) (by decide) y)))
    (hR : IsCoCartesianEdge p (G.app _ (sideAt (a := (1, 0)) (b := (1, 1)) (by decide) y)))
    (a b : Fin 2 × Fin 2) (h : a ≤ b) : IsCoCartesianEdge p (G.app _ (sideAt h y)) := by
  let yy := Z.map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op y
  have hδ : ∀ i : Fin 3, Z.δ i yy = Z.σ 0 y := fun i => by
    simp only [yy, SimplicialObject.δ, SimplicialObject.σ, ← Functor.map_comp_apply,
      ← op_comp]
    exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => Z.map φ.op y) (Subsingleton.elim _ _)
  let tri : ∀ m : Fin 2 × Fin 2, (0, 0) ≤ m → m ≤ (1, 1) → (Sq.{u} ⊗ Z) _⦋2⦌ := fun m hm hm' =>
    ((stdSimplex.triangle 0 m.1 1 hm.1 hm'.1, stdSimplex.triangle 0 m.2 1 hm.2 hm'.2), yy)
  have hface : ∀ (m : Fin 2 × Fin 2) (hm : (0, 0) ≤ m) (hm' : m ≤ (1, 1)),
      E.δ 2 (G.app _ (tri m hm hm')) = G.app _ (sideAt hm y) ∧
        E.δ 1 (G.app _ (tri m hm hm')) = G.app _ (sideAt (hm.trans hm') y) ∧
          E.δ 0 (G.app _ (tri m hm hm')) = G.app _ (sideAt hm' y) := fun m hm hm' => by
    refine ⟨?_, ?_, ?_⟩ <;>
      exact (δ_naturality_apply G _ _).symm.trans (congrArg (G.app _) (Prod.ext (Prod.ext
        (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
        (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)) (hδ _)))
  have hdiag : IsCoCartesianEdge p
      (G.app _ (sideAt (a := (0, 0)) (b := (1, 1)) (by decide) y)) := by
    obtain ⟨e₂, e₁, e₀⟩ := hface (1, 0) (by decide) (by decide)
    rw [← e₁]
    exact IsCoCartesianEdge.long_of_triangle hp _ (e₂ ▸ hT) (e₀ ▸ hR)
  have hL : IsCoCartesianEdge p
      (G.app _ (sideAt (a := (0, 1)) (b := (1, 1)) (by decide) y)) := by
    obtain ⟨e₂, e₁, e₀⟩ := hface (0, 1) (by decide) (by decide)
    rw [← e₀]
    exact IsCoCartesianEdge.second_of_triangle hp _ (e₂ ▸ hD) (e₁ ▸ hdiag)
  by_cases hab : a = b
  · subst hab
    refine (congrArg (IsCoCartesianEdge p) ?_).mpr (isCoCartesianEdge_σ hp
      (G.app _ ((unitSquareVertex a.1 a.2, y) : (Sq.{u} ⊗ Z) _⦋0⦌)))
    refine (congrArg (fun e => G.app (op ⦋1⦌) e) (?_ : sideAt h y = (Sq.{u} ⊗ Z).σ 0
      ((unitSquareVertex a.1 a.2, y) : (Sq.{u} ⊗ Z) _⦋0⦌))).trans (σ_naturality_apply G 0 _)
    refine Prod.ext (Prod.ext ?_ ?_) rfl
    all_goals exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl
  · obtain ⟨a₁, a₂⟩ := a
    obtain ⟨b₁, b₂⟩ := b
    fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂
    all_goals first
      | exact absurd rfl hab
      | exact absurd h (by decide)
      | exact hT
      | exact hD
      | exact hR
      | exact hdiag
      | exact hL

/-! ### On fine arrows -/

section Fine

variable {D : SSet.{u}} {t : D ⟶ NFin.{u}} {σ : (Δ[0] : SSet.{u}) ⟶ D} {S : Set ℕ}

/-- Chains in the fine arrows lie in the part of their members. -/
theorem mem_fineUsing_of_vertices {T : Set ℕ} {W : SSet.{u}}
    (Φ : W ⟶ (fineUsing t σ S : SSet.{u})) {d : SimplexCategoryᵒᵖ} (w : W.obj d)
    (h : ∀ l : Fin (d.unop.len + 1),
      (Φ.app _ (W.map (SimplexCategory.const ⦋0⦌ d.unop l).op w)).1 ∈
        (fineUsing t σ T).obj (op ⦋0⦌)) : (Φ.app d w).1 ∈ (fineUsing t σ T).obj d := by
  intro l
  have h' := (mem_fineUsing_vertex_iff t _).1 (h l)
  rw [NatTrans.naturality_apply Φ] at h'
  exact h'

/-- A homotopy that forgets members: from the identity, into arrows that use only those in `C`,
over inert maps of indices that lose the others. -/
def IsForgetting (C : Set ℕ)
    (j : (fineUsing t σ S : SSet.{u}) ⟶ nerve (StructuredArrow (source t σ) (𝟭 FinPtd.{u})))
    (H : (fineUsing t σ S : SSet.{u}) ⊗ Δ[1] ⟶ (fineUsing t σ S : SSet.{u})) : Prop :=
  ι₀ ≫ H = 𝟙 _ ∧ (∀ x : (fineUsing t σ S : SSet.{u}) _⦋0⦌, ((ι₁ ≫ H).app _ x).1 ∈
      (fineUsing t σ C).obj (op ⦋0⦌)) ∧
    ∀ x : (fineUsing t σ S : SSet.{u}) _⦋0⦌,
      ∃ f : objectAt j x ⟶ objectAt ((ι₁ ≫ H) ≫ j) x,
        FinPtd.IsInert f.right ∧ (∀ z, f.right z = none ↔ z ∉ keep C (objectAt j x)) ∧
        t.app _ ((altSlice.forget (σ ≫ 𝟙 D)).app _ (componentEdge H rfl rfl x).edge.1) =
          ComposableArrows.mk₁ f.right

variable {j : (fineUsing t σ S : SSet.{u}) ⟶ nerve (StructuredArrow (source t σ) (𝟭 FinPtd.{u}))}
  {C : Set ℕ} {H : (fineUsing t σ S : SSet.{u}) ⊗ Δ[1] ⟶ (fineUsing t σ S : SSet.{u})}

/-- Forgetting uses no new members. -/
theorem IsForgetting.mem_fineUsing (hH : IsForgetting C j H)
    (hj : IsIndexLift t σ (fineUsing t σ S).ι j) (T : Set ℕ)
    (x : (fineUsing t σ S : SSet.{u}) _⦋0⦌) (e : Fin 2)
    (hx : x.1 ∈ (fineUsing t σ T).obj (op ⦋0⦌)) :
    (H.app _ (x, stdSimplex.obj₀Equiv.symm e)).1 ∈ (fineUsing t σ T).obj (op ⦋0⦌) := by
  fin_cases e
  · rw [app_eq_self hH.1 x _ fun _ => rfl]
    exact hx
  · rw [← ι₁_app_eq H x _ fun _ => rfl]
    obtain ⟨f, -⟩ := hH.2.2 x
    refine (mem_fineUsing_vertex_iff t _).2
      ⟨((mem_fineUsing_vertex_iff t _).1 (hH.2.1 x)).1, ?_⟩
    refine (usesOnly_iff ((hj.comp (ι₁ ≫ H))) x T).2 fun i hi => ?_
    refine (congrFun (StructuredArrow.w f) i).symm.trans ?_
    change ((objectAt j x).hom i).bind f.right = _
    rw [(usesOnly_iff hj x T).1 ((mem_fineUsing_vertex_iff t _).1 hx).2 i hi]
    rfl

/-- Two forgettings: the parts. -/
theorem composeSquare_mem_fineUsing {A B : Set ℕ}
    {HA HB : (fineUsing t σ S : SSet.{u}) ⊗ Δ[1] ⟶ (fineUsing t σ S : SSet.{u})}
    (hA : IsForgetting A j HA) (hB : IsForgetting B j HB)
    (hj : IsIndexLift t σ (fineUsing t σ S).ι j) {d : SimplexCategoryᵒᵖ}
    (z : (Sq.{u} ⊗ (fineUsing t σ S : SSet.{u})).obj d) (T : Set ℕ)
    (h : z.2.1 ∈ (fineUsing t σ T).obj d ∨
      (T = A ∧ ∀ l, (CoherentNerve.squareVertices z.1 l).1 = 1) ∨
        (T = B ∧ ∀ l, (CoherentNerve.squareVertices z.1 l).2 = 1)) :
    ((composeSquare HA HB).app d z).1 ∈ (fineUsing t σ T).obj d := by
  refine mem_fineUsing_of_vertices _ z fun l => ?_
  rw [composeSquare_map_const]
  obtain h | ⟨rfl, h⟩ | ⟨rfl, h⟩ := h
  · have h' := (fineUsing t σ T).map (SimplexCategory.const ⦋0⦌ d.unop l).op h
    exact hB.mem_fineUsing hj T _ _ (hA.mem_fineUsing hj T _ _ h')
  · rw [h l]
    refine hB.mem_fineUsing hj T _ _ ?_
    rw [← ι₁_app_eq HA _ _ fun _ => rfl]
    exact hA.2.1 _
  · rw [h l, ← ι₁_app_eq HB _ _ fun _ => rfl]
    exact hB.2.1 _

/-- Two forgettings: the indices. -/
theorem isCovering_of_isForgetting {A B : Set ℕ}
    {j : (fineUsing t σ (A ∪ B) : SSet.{u}) ⟶
      nerve (StructuredArrow (source t σ) (𝟭 FinPtd.{u}))}
    (hj : IsIndexLift t σ (fineUsing t σ (A ∪ B)).ι j)
    {HA : (fineUsing t σ (A ∪ B) : SSet.{u}) ⊗ Δ[1] ⟶ (fineUsing t σ (A ∪ B) : SSet.{u})}
    (y : (fineUsing t σ (A ∪ B) : SSet.{u}) _⦋0⦌)
    (f : objectAt j y ⟶ objectAt ((ι₁ ≫ HA) ≫ j) y) {G : StructuredArrow (source t σ) (𝟭 _)}
    (g : objectAt j y ⟶ G) {K : StructuredArrow (source t σ) (𝟭 _)}
    (h : objectAt ((ι₁ ≫ HA) ≫ j) y ⟶ K)
    (hf : FinPtd.IsInert f.right ∧ ∀ z, f.right z = none ↔ z ∉ keep A (objectAt j y))
    (hg : FinPtd.IsInert g.right ∧ ∀ z, g.right z = none ↔ z ∉ keep B (objectAt j y))
    (hh : FinPtd.IsInert h.right ∧
      ∀ z, h.right z = none ↔ z ∉ keep B (objectAt ((ι₁ ≫ HA) ≫ j) y)) :
    IsCovering f.right g.right h.right := by
  refine ⟨⟨hf.1, hg.1, hh.1⟩, fun i => ?_, fun i => ?_⟩
  · have hy := (mem_fineUsing_vertex_iff t _).1 y.2
    exact (mem_keep_or_mem_keep ((isFine_iff hj y).1 hy.1) ((usesOnly_iff hj y _).1 hy.2) i).imp
      (fun hi e => (hf.2 i).1 e hi) fun hi e => (hg.2 i).1 e hi
  · change (f.right i).bind h.right ≠ none ↔ _
    rw [ne_eq, ne_eq, ne_eq, hg.2, not_not]
    cases hz : f.right i with
    | none => simp
    | some z =>
      rw [Option.bind_some]
      refine Iff.trans ?_ (and_iff_right (Option.some_ne_none z)).symm
      refine (not_congr (hh.2 z)).trans (not_not.trans ?_)
      rw [mem_keep, mem_keep]
      refine forall₂_congr fun k _ => not_congr ?_
      refine (iff_of_eq (congrArg (· = some z) (congrFun (StructuredArrow.w f) k).symm)).trans ?_
      change ((objectAt j y).hom k).bind f.right = some z ↔ _
      rw [Option.bind_eq_some_iff]
      exact ⟨fun ⟨z', h₁, h₂⟩ => h₁.trans (congrArg some ((hf.1 z).unique h₂ hz)),
        fun h₁ => ⟨i, h₁, hz⟩⟩

end Fine

variable {D E : SSet.{u}} [Quasicategory D] (t₀ : D ⟶ E) (p : E ⟶ NFin.{u})
  [InnerFibration p] [InnerFibration (t₀ ≫ p)] {σ : (Δ[0] : SSet.{u}) ⟶ D}

/-- **The square of two forgettings.** -/
theorem exists_memberSquare
    (hlift : ∀ (x : D _⦋0⦌) (f : NFin.{u} _⦋1⦌), NFin.δ 1 f = (t₀ ≫ p).app _ x →
      NFin.IsInertEdge f →
        ∃ e : D _⦋1⦌, D.δ 1 e = x ∧ (t₀ ≫ p).app _ e = f ∧ IsCoCartesianEdge (t₀ ≫ p) e)
    (hN : ∀ e : D _⦋1⦌, IsCoCartesianEdge (t₀ ≫ p) e → NFin.IsInertEdge ((t₀ ≫ p).app _ e) →
      IsCoCartesianEdge p (t₀.app _ e))
    (A B : Set ℕ) :
    ∃ Φ : Sq.{u} ⊗ (fineUsing (t₀ ≫ p) σ (A ∪ B) : SSet.{u}) ⟶
        (fineUsing (t₀ ≫ p) σ (A ∪ B) : SSet.{u}),
      atCorner (0, 0) _ ≫ Φ = 𝟙 _ ∧
      (∀ (T : Set ℕ) d (z : (Sq.{u} ⊗ (fineUsing (t₀ ≫ p) σ (A ∪ B) : SSet.{u})).obj d),
        z.2.1 ∈ (fineUsing (t₀ ≫ p) σ T).obj d →
          (Φ.app d z).1 ∈ (fineUsing (t₀ ≫ p) σ T).obj d) ∧
      (∀ d (z : (Sq.{u} ⊗ (fineUsing (t₀ ≫ p) σ (A ∪ B) : SSet.{u})).obj d),
        (∀ l, (CoherentNerve.squareVertices z.1 l).1 = 1) →
          (Φ.app d z).1 ∈ (fineUsing (t₀ ≫ p) σ A).obj d) ∧
      (∀ d (z : (Sq.{u} ⊗ (fineUsing (t₀ ≫ p) σ (A ∪ B) : SSet.{u})).obj d),
        (∀ l, (CoherentNerve.squareVertices z.1 l).2 = 1) →
          (Φ.app d z).1 ∈ (fineUsing (t₀ ≫ p) σ B).obj d) ∧
      (∀ (a b : Fin 2 × Fin 2) (h : a ≤ b) y, IsCoCartesianEdge p ((Φ ≫ Subcomplex.ι _ ≫
        altSlice.forget (σ ≫ 𝟙 D) ≫ t₀).app _ (sideAt h y))) ∧
      ∀ y, ∃ Ψ : Fin 2 × Fin 2 ⥤ FinPtd.{u}, CoherentNerve.squareNerveMap Ψ =
          lift (𝟙 _) (SSet.const y) ≫ Φ ≫ Subcomplex.ι _ ≫ altSlice.forget (σ ≫ 𝟙 D) ≫ t₀ ≫ p ∧
        IsCovering (top Ψ) (down Ψ) (rightSide Ψ) := by
  obtain ⟨HA, hA₀, -, hAc, hAend, hAi⟩ :=
    exists_memberHomotopy (t := t₀ ≫ p) (σ := σ) hlift A (A ∪ B)
  obtain ⟨HB, hB₀, -, hBc, hBend, hBi⟩ :=
    exists_memberHomotopy (t := t₀ ≫ p) (σ := σ) hlift B (A ∪ B)
  obtain ⟨j, hj⟩ := exists_lift_index (t₀ ≫ p) σ (fineUsing (t₀ ≫ p) σ (A ∪ B)).ι
  have hmono : ∀ {C : Set ℕ} {H : (fineUsing (t₀ ≫ p) σ (A ∪ B) : SSet.{u}) ⊗ Δ[1] ⟶
      (fineUsing (t₀ ≫ p) σ (A ∪ B) : SSet.{u})},
      (∀ x : (fineUsing (t₀ ≫ p) σ (A ∪ B) : SSet.{u}) _⦋0⦌, ((ι₁ ≫ H).app _ x).1 ∈
          (fineUsing (t₀ ≫ p) σ ((A ∪ B) ∩ C)).obj (op ⦋0⦌)) →
      ∀ x : (fineUsing (t₀ ≫ p) σ (A ∪ B) : SSet.{u}) _⦋0⦌,
        ((ι₁ ≫ H).app _ x).1 ∈ (fineUsing (t₀ ≫ p) σ C).obj (op ⦋0⦌) := fun h x =>
    (mem_fineUsing_vertex_iff _ _).2
      (((mem_fineUsing_vertex_iff _ _).1 (h x)).imp id fun h => h.mono Set.inter_subset_right)
  have hFA : IsForgetting A j HA := ⟨hA₀, hmono hAend, hAi j hj⟩
  have hFB : IsForgetting B j HB := ⟨hB₀, hmono hBend, hBi j hj⟩
  refine ⟨composeSquare HA HB, atCorner_composeSquare hA₀ hB₀,
    fun T d z hz => composeSquare_mem_fineUsing hFA hFB hj z T (Or.inl hz),
    fun d z hz => composeSquare_mem_fineUsing hFA hFB hj z A (Or.inr (Or.inl ⟨rfl, hz⟩)),
    fun d z hz => composeSquare_mem_fineUsing hFA hFB hj z B (Or.inr (Or.inr ⟨rfl, hz⟩)), ?_,
    fun y => ?_⟩
  · intro a b h y
    refine isCoCartesianEdge_sideAt inferInstance _ y ?_ ?_ ?_ a b h
    · refine (congrArg (fun e => IsCoCartesianEdge p ((Subcomplex.ι _ ≫ altSlice.forget (σ ≫ 𝟙 D)
        ≫ t₀).app _ e)) (composeSquare_top hB₀ y)).mpr (hN _ (hAc y) ?_)
      obtain ⟨f, hf, -, he⟩ := hFA.2.2 y
      exact (congrArg NFin.IsInertEdge he).mpr hf
    · refine (congrArg (fun e => IsCoCartesianEdge p ((Subcomplex.ι _ ≫ altSlice.forget (σ ≫ 𝟙 D)
        ≫ t₀).app _ e)) (composeSquare_down hA₀ y)).mpr (hN _ (hBc y) ?_)
      obtain ⟨f, hf, -, he⟩ := hFB.2.2 y
      exact (congrArg NFin.IsInertEdge he).mpr hf
    · refine (congrArg (fun e => IsCoCartesianEdge p ((Subcomplex.ι _ ≫ altSlice.forget (σ ≫ 𝟙 D)
        ≫ t₀).app _ e)) (composeSquare_right y)).mpr (hN _ (hBc _) ?_)
      obtain ⟨f, hf, -, he⟩ := hFB.2.2 ((ι₁ ≫ HA).app _ y)
      exact (congrArg NFin.IsInertEdge he).mpr hf
  -- the indices
  obtain ⟨Ψ, hΨ⟩ := exists_squareNerveMap_eq (lift (𝟙 _) (SSet.const y) ≫ composeSquare HA HB ≫
    Subcomplex.ι _ ≫ altSlice.forget (σ ≫ 𝟙 D) ≫ t₀ ≫ p)
  refine ⟨Ψ, hΨ, ?_⟩
  obtain ⟨f, hfi, hfn, hft⟩ := hFA.2.2 y
  obtain ⟨g, hgi, hgn, hgt⟩ := hFB.2.2 y
  obtain ⟨h, hhi, hhn, hht⟩ := hFB.2.2 ((ι₁ ≫ HA).app _ y)
  have hmk : ∀ (a b : Fin 2 × Fin 2) (hab : a ≤ b)
      (e : (fineUsing (t₀ ≫ p) σ (A ∪ B) : SSet.{u}) _⦋1⦌),
      (composeSquare HA HB).app _ (sideAt hab y) = e →
        ComposableArrows.mk₁ (Ψ.map (homOfLE hab)) =
          (t₀ ≫ p).app _ ((altSlice.forget (σ ≫ 𝟙 D)).app _ e.1) := by
    rintro a b hab _ rfl
    exact (CoherentNerve.squareNerveMap_edge Ψ a.1 a.2 b.1 b.2 hab.1 hab.2).symm.trans
      ((ConcreteCategory.congr_hom (NatTrans.congr_app hΨ (op ⦋1⦌)) (sideEdge hab).edge).trans
        (congrArg (fun w => (composeSquare HA HB ≫ Subcomplex.ι _ ≫ altSlice.forget (σ ≫ 𝟙 D) ≫
          t₀ ≫ p).app (op ⦋1⦌) ((sideEdge hab).edge, w))
          (const_app_one y (sideEdge.{u} hab).edge)))
  exact exists_sides_eq Ψ f.right g.right h.right
    ((hmk _ _ _ _ (composeSquare_top hB₀ y)).trans hft)
    ((hmk _ _ _ _ (composeSquare_down hA₀ y)).trans hgt)
    ((hmk _ _ _ _ (composeSquare_right y)).trans hht) IsCovering
    (isCovering_of_isForgetting hj y f g h ⟨hfi, hfn⟩ ⟨hgi, hgn⟩ ⟨hhi, hhn⟩)

end FieldTheoryResults.DefectTriple.MemberDeformation

end
