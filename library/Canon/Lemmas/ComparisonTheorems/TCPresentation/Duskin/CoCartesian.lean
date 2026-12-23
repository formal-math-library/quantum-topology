/-
The coCartesian edges of the Duskin nerve over the nerve of a category.
-/
import Canon.InfinityCat.CoCartesian
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.Edges
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.Quasicategory

/-!
# CoCartesian edges of the Duskin nerve

Let `p` be a map from the Duskin nerve of a bicategory to the nerve of a category.  The edge of a
1-cell `e` is `p`-coCartesian if composition with `e` is an equivalence between the groupoids of
1-cells over an arrow and over its composite with the arrow of `e`.

* `ComparisonTheorems.TCPresentation.IsCoCartesianCell`: the condition on a 1-cell.
* `ComparisonTheorems.TCPresentation.IsCoCartesianCell.isCoCartesianEdge`: its edge is coCartesian.
-/

open CategoryTheory Simplicial SSet Bicategory Opposite Published2.DuskinNerve stdSimplex
open InfinityCat

universe u v w w'

namespace ComparisonTheorems.TCPresentation

section Nerve

variable {D : Type u} [Category.{0} D] {n : ℕ}

/-- An edge of the nerve between two objects is an arrow. -/
theorem exists_eq_mk₁ (s : ComposableArrows D 1) {x y : D} (h₀ : s.obj 0 = x) (h₁ : s.obj 1 = y) :
    ∃ b : x ⟶ y, s = ComposableArrows.mk₁ b := by
  obtain ⟨_, _, b, rfl⟩ := ComposableArrows.mk₁_surjective s
  subst h₀ h₁
  exact ⟨b, rfl⟩

/-- The arrows on the edges of a simplex of the nerve compose. -/
theorem comp_eq_of_simplex (τ : Δ[n] ⟶ nerve D) {i j l : Fin (n + 1)} (h : i ≤ j) (h' : j ≤ l)
    {x y z : D} {a : x ⟶ y} {b : y ⟶ z} {c : x ⟶ z}
    (ha : τ.app _ (stdEdge h).edge = ComposableArrows.mk₁ a)
    (hb : τ.app _ (stdEdge h').edge = ComposableArrows.mk₁ b)
    (hc : τ.app _ (stdEdge (h.trans h')).edge = ComposableArrows.mk₁ c) : a ≫ b = c :=
  (nerve.nonempty_compStruct_iff _ _ _).1 ⟨.mk (τ.app _ (stdTriangle h h').simplex)
    (((stdTriangle h h').map τ).d₂.trans ha) (((stdTriangle h h').map τ).d₀.trans hb)
    (((stdTriangle h h').map τ).d₁.trans hc)⟩

/-- The second edge of a triangle of the nerve starts where the first ends. -/
theorem obj_zero_eq_obj_one (τ : Δ[n] ⟶ nerve D) {i j l : Fin (n + 1)} (h : i ≤ j) (h' : j ≤ l) :
    (τ.app _ (stdEdge h').edge : ComposableArrows D 1).obj 0 =
      (τ.app _ (stdEdge h).edge : ComposableArrows D 1).obj 1 :=
  congrArg (fun s : ComposableArrows D 0 => s.obj 0)
    (((stdEdge h').map τ).src_eq.trans ((stdEdge h).map τ).tgt_eq.symm)

/-- The second and the third edge of a triangle of the nerve end at the same object. -/
theorem obj_one_eq_obj_one (τ : Δ[n] ⟶ nerve D) {i j l : Fin (n + 1)} (h : i ≤ l) (h' : j ≤ l) :
    (τ.app _ (stdEdge h').edge : ComposableArrows D 1).obj 1 =
      (τ.app _ (stdEdge h).edge : ComposableArrows D 1).obj 1 :=
  congrArg (fun s : ComposableArrows D 0 => s.obj 0)
    (((stdEdge h').map τ).tgt_eq.trans ((stdEdge h).map τ).tgt_eq.symm)

/-- The vertices of the tetrahedron opposite to the first vertex of a 4-simplex. -/
theorem eq_of_opposite_first : ∀ {i j l m : Fin 5}, i < j → j < l → l < m →
    (∀ a, a = 0 ∨ a = i ∨ a = j ∨ a = l ∨ a = m) → i = 1 ∧ j = 2 ∧ l = 3 ∧ m = 4 := by
  intro i j l m h₁ h₂ h₃ h
  have e₁ := h 1
  have e₂ := h 2
  have e₃ := h 3
  have e₄ := h 4
  simp only [Fin.ext_iff, Fin.lt_def] at *
  omega

/-- The vertices of the edge opposite to the first vertex of a triangle. -/
theorem eq_one_two_of_le : ∀ {i j : Fin 3}, i ≤ j → i = 1 ∨ j = 1 → i = 2 ∨ j = 2 →
    i = 1 ∧ j = 2 := by decide

/-- The edge of a triangle outside the horn at the first vertex. -/
theorem eq_stdEdge_of_not_mem_horn_two {s : (Δ[2] : SSet.{u}) _⦋1⦌}
    (hs : s ∉ (Λ[2, 0] : (Δ[2] : SSet.{u}).Subcomplex).obj (op ⦋1⦌)) :
    s = (stdEdge (show (1 : Fin 3) ≤ 2 by decide)).edge := by
  rw [mem_horn_iff_notMem_range, not_exists] at hs
  have key : ∀ a : Fin 3, a ≠ 0 → s 0 = a ∨ s 1 = a := fun a ha => by
    by_contra h
    refine hs a ⟨ha, ?_⟩
    rintro ⟨b, hb⟩
    fin_cases b
    · exact h (Or.inl hb)
    · exact h (Or.inr hb)
  have h₀ := eq_one_two_of_le (monotone_apply s (Fin.zero_le 1)) (key 1 (by decide))
    (key 2 (by decide))
  refine stdSimplex.ext _ _ fun b => ?_
  fin_cases b
  · exact h₀.1
  · exact h₀.2

/-- A simplex of the nerve is determined by its restriction to a horn and by its edges outside the
horn. -/
theorem hom_ext_of_horn {q : Fin (n + 3)} {φ ψ : Δ[n + 2] ⟶ nerve D}
    (h : (Λ[n + 2, q]).ι ≫ φ = (Λ[n + 2, q]).ι ≫ ψ)
    (h' : ∀ s : (Δ[n + 2] : SSet.{u}) _⦋1⦌,
      s ∉ (Λ[n + 2, q] : (Δ[n + 2] : SSet.{u}).Subcomplex).obj (op ⦋1⦌) →
        φ.app _ s = ψ.app _ s) : φ = ψ := by
  have key : ∀ {d : SimplexCategoryᵒᵖ} (s : (Δ[n + 2] : SSet.{u}).obj d),
      s ∈ (Λ[n + 2, q] : (Δ[n + 2] : SSet.{u}).Subcomplex).obj d → φ.app _ s = ψ.app _ s :=
    fun {d} s hs => congrArg (fun θ : (Λ[n + 2, q] : SSet.{u}) ⟶ nerve D => θ.app d ⟨s, hs⟩) h
  refine nerve.hom_ext_of_edges (fun s => key s ?_) fun s => ?_
  · rw [horn_obj_zero]
    trivial
  · by_cases hs : s ∈ (Λ[n + 2, q] : (Δ[n + 2] : SSet.{u}).Subcomplex).obj (op ⦋1⦌)
    · exact key s hs
    · exact h' s hs

end Nerve

section

variable {B : Type v} [Bicategory.{w, w'} B] {D : Type (max v w w')} [Category.{0} D]
  {π₀ : B → D} (π : ∀ {x y : B}, (x ⟶ y) → (π₀ x ⟶ π₀ y)) {x y : B}

/-- A 1-cell `e` is *coCartesian* for a functor `π` to a category if composition with `e` is an
equivalence between the groupoid of the 1-cells over an arrow `b` and the groupoid of the 1-cells
over `π e ≫ b`. -/
structure IsCoCartesianCell (e : x ⟶ y) : Prop where
  exists_comp_iso {z : B} (h : x ⟶ z) (b : π₀ y ⟶ π₀ z) :
    π e ≫ b = π h → ∃ g : y ⟶ z, π g = b ∧ Nonempty (e ≫ g ≅ h)
  bijective {z : B} (g g' : y ⟶ z) :
    π g = π g' → Function.Bijective fun θ : g ≅ g' => whiskerLeftIso e θ

variable {π}

/-- Being coCartesian depends only on the edge. -/
theorem IsCoCartesianCell.of_cellEdge_eq {e : x ⟶ y} (he : IsCoCartesianCell π e) {x' y' : B}
    {e' : x' ⟶ y'} (h : cellEdge e' = cellEdge e) : IsCoCartesianCell π e' := by
  obtain ⟨rfl, rfl, h⟩ := heq_of_cellEdge_eq h
  obtain rfl := eq_of_heq h
  exact he

variable {p : duskinNerve B ⟶ nerve D}
  (hπ : ∀ {x y : B} (f : x ⟶ y), p.app _ (cellEdge f) = ComposableArrows.mk₁ (π f))

include hπ

/-- The arrows on the edges of a map to the nerve that lies below a diagram. -/
theorem app_edge_eq_mk₁ {K L : SSet.{max v w w'}} {i : K ⟶ L} {τ : L ⟶ nerve D} {V : Diagram K B}
    (h : V.toHom ≫ p = i ≫ τ) {a b : K _⦋0⦌} (e : Edge a b) :
    τ.app _ (e.map i).edge = ComposableArrows.mk₁ (π (V.map e)) :=
  (congrArg (fun θ : K ⟶ nerve D => θ.app _ e.edge) h).symm.trans
    ((congrArg (p.app _) (toHom_app_edge V e)).trans (hπ _))

/-- A diagram on a horn of dimension two whose first edge is a coCartesian 1-cell extends over a
given simplex of the nerve. -/
theorem IsCoCartesianCell.exists_extension_two {V : Diagram (Horn₂.{max v w w'} 0) B}
    (he : IsCoCartesianCell π (V.map (hornEdge₂ (i := 0) (j := 1) (by decide) ⟨2, by decide⟩)))
    {τ : Δ[2] ⟶ nerve D} (h : V.toHom ≫ p = (Λ[2, 0]).ι ≫ τ) :
    ∃ E : Diagram (Δ[2] : SSet.{max v w w'}) B, E.comap (Λ[2, 0]).ι = V ∧ E.toHom ≫ p = τ := by
  have h01 : (0 : Fin 3) ≤ 1 := by decide
  have h12 : (1 : Fin 3) ≤ 2 := by decide
  let e₁ : Edge (hornPt.{max v w w'} (q := 0) 0) (hornPt 1) := hornEdge₂ h01 ⟨2, by decide⟩
  let e₂ : Edge (hornPt.{max v w w'} (q := 0) 0) (hornPt 2) :=
    hornEdge₂ (h01.trans h12) ⟨1, by decide⟩
  have ha := app_edge_eq_mk₁ hπ h e₁
  have hc := app_edge_eq_mk₁ hπ h e₂
  obtain ⟨b, hb⟩ := exists_eq_mk₁ (τ.app _ (stdEdge h12).edge)
    ((obj_zero_eq_obj_one τ h01 h12).trans (congrArg (fun s : ComposableArrows D 1 => s.obj 1) ha))
    ((obj_one_eq_obj_one τ (h01.trans h12) h12).trans
      (congrArg (fun s : ComposableArrows D 1 => s.obj 1) hc))
  obtain ⟨g, hg, ⟨θ⟩⟩ := he.exists_comp_iso (V.map e₂) b (comp_eq_of_simplex τ h01 h12 ha hb hc)
  have hE := comap_two V θ (fun e => congrArg V.map (hornEdge₂_ext e _))
    (fun e => by
      obtain ⟨a, h₀, h₁, h₂⟩ := exists_ne_of_edge e
      omega) fun e => congrArg V.map (hornEdge₂_ext e _)
  refine ⟨_, hE, hom_ext_of_horn (q := 0) ?_ fun s hs => ?_⟩
  · rw [← Category.assoc, ← toHom_comap, hE, h]
  · obtain rfl : s = (stdEdge h12).edge := eq_stdEdge_of_not_mem_horn_two hs
    exact ((congrArg (p.app _) (toHom_app_edge _ (stdEdge h12))).trans (hπ g)).trans
      ((congrArg ComposableArrows.mk₁ hg).trans hb.symm)

/-- A diagram on a horn of dimension three whose first edge is a coCartesian 1-cell extends if it
lies over a simplex of the nerve. -/
theorem IsCoCartesianCell.exists_extension_three
    {V : Diagram ((Λ[3, 0] : (Δ[3] : SSet.{max v w w'}).Subcomplex) : SSet.{max v w w'}) B}
    (he : IsCoCartesianCell π (hornMap V (show (0 : Fin 4) ≤ 1 by decide)))
    {τ : Δ[3] ⟶ nerve D} (h : V.toHom ≫ p = (Λ[3, 0]).ι ≫ τ) :
    ∃ E : Diagram (Δ[3] : SSet.{max v w w'}) B, E.comap (Λ[3, 0]).ι = V := by
  have h01 : (0 : Fin 4) ≤ 1 := by decide
  have h12 : (1 : Fin 4) ≤ 2 := by decide
  have h23 : (2 : Fin 4) ≤ 3 := by decide
  have hp := fun {i j : Fin 4} (hij : i ≤ j) =>
    app_edge_eq_mk₁ hπ h (subEdge (containsEdges_horn.{max v w w'} le_rfl 0) hij)
  obtain ⟨θ, hθ⟩ := (he.bijective (hornMap V h12 ≫ hornMap V h23) (hornMap V (h12.trans h23))
    ((comp_eq_of_iso hπ (Iso.refl _)).symm.trans
      (comp_eq_of_simplex τ h12 h23 (hp h12) (hp h23) (hp (h12.trans h23))))).2
    ((α_ _ _ _).symm ≪≫ whiskerRightIso (hornComp₃ V h01 h12 (by decide)) (hornMap V h23) ≪≫
      hornComp₃ V (h01.trans h12) h23 (by decide) ≪≫
        (hornComp₃ V h01 (h12.trans h23) (by decide)).symm)
  refine exists_extension_horn_three V h12 h23 (by decide) (by decide) θ fun Θ hΘ hΘ' => ?_
  have hθ' := congrArg Iso.hom hθ
  rw [hΘ', hΘ h01 h12 ((stdTriangle_mem_horn_iff _ _).2 (by decide)),
    hΘ (h01.trans h12) h23 ((stdTriangle_mem_horn_iff _ _).2 (by decide)),
    hΘ h01 (h12.trans h23) ((stdTriangle_mem_horn_iff _ _).2 (by decide))]
  simp only [whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom] at hθ'
  rw [IsTetrahedron, hθ']
  simp

/-- The equation of a tetrahedron holds if it holds after composition with a coCartesian 1-cell. -/
theorem IsCoCartesianCell.isTetrahedron {a b c d e : B} {ab : a ⟶ b} (he : IsCoCartesianCell π ab)
    {bc : b ⟶ c} {cd : c ⟶ d} {de : d ⟶ e} {bd : b ⟶ d} {ce : c ⟶ e} {be : b ⟶ e}
    {bcd : bc ≫ cd ≅ bd} {bce : bc ≫ ce ≅ be} {bde : bd ≫ de ≅ be} {cde : cd ≫ de ≅ ce}
    (h : ab ◁ (bcd.hom ▷ de ≫ bde.hom) = ab ◁ ((α_ bc cd de).hom ≫ bc ◁ cde.hom ≫ bce.hom)) :
    IsTetrahedron bcd bde cde bce :=
  congrArg Iso.hom ((he.bijective _ _ (eq_of_iso hπ (whiskerRightIso bcd de ≪≫ bde))).1
    (a₁ := whiskerRightIso bcd de ≪≫ bde) (a₂ := α_ bc cd de ≪≫ whiskerLeftIso bc cde ≪≫ bce)
    (Iso.ext h))

/-- A diagram on a horn of dimension four whose first edge is a coCartesian 1-cell extends. -/
theorem IsCoCartesianCell.exists_extension_four
    {V : Diagram ((Λ[4, 0] : (Δ[4] : SSet.{max v w w'}).Subcomplex) : SSet.{max v w w'}) B}
    (he : IsCoCartesianCell π (V.map (subEdge (containsEdges_horn.{max v w w'} (by omega) 0)
      (show (0 : Fin 5) ≤ 1 by decide)))) :
    ∃ E : Diagram (Δ[4] : SSet.{max v w w'}) B, E.comap (Λ[4, 0]).ι = V := by
  have h01 : (0 : Fin 5) ≤ 1 := by decide
  have h12 : (1 : Fin 5) ≤ 2 := by decide
  have h23 : (2 : Fin 5) ≤ 3 := by decide
  have h34 : (3 : Fin 5) ≤ 4 := by decide
  refine exists_extension_horn le_rfl 0 V fun {i j l m} h₁ h₂ h₃ h₁' h₂' h₃' h t₃ t₁ t₀ t₂ => ?_
  change IsTetrahedron (hornComp V h₁ h₂) (hornComp V (h₁.trans h₂) h₃) (hornComp V h₂ h₃)
    (hornComp V h₁ (h₂.trans h₃))
  obtain ⟨rfl, rfl, rfl, rfl⟩ := eq_of_opposite_first h₁' h₂' h₃' h
  exact he.isTetrahedron hπ (IsTetrahedron.whiskerLeft_bcde
    (isTetrahedron_hornComp V h01 h12 h23 (by decide))
    (isTetrahedron_hornComp V h01 h12 (h23.trans h34) (by decide))
    (isTetrahedron_hornComp V h01 (h12.trans h23) h34 (by decide))
    (isTetrahedron_hornComp V (h01.trans h12) h23 h34 (by decide)))

omit hπ in
/-- An extension of a diagram on a horn of dimension at least three lies over a simplex of the nerve
if the diagram does. -/
theorem toHom_comp_eq_of_horn {n : ℕ} (hn : 1 ≤ n) {q : Fin (n + 3)}
    {V : Diagram ((Λ[n + 2, q] : (Δ[n + 2] : SSet.{max v w w'}).Subcomplex) : SSet.{max v w w'}) B}
    {τ : Δ[n + 2] ⟶ nerve D} (h : V.toHom ≫ p = (Λ[n + 2, q]).ι ≫ τ)
    {E : Diagram (Δ[n + 2] : SSet.{max v w w'}) B} (hE : E.comap (Λ[n + 2, q]).ι = V) :
    E.toHom ≫ p = τ := by
  refine hom_ext_of_horn (q := q) ?_ fun s hs => absurd (containsEdges_horn (by omega) q s) hs
  rw [← Category.assoc, ← toHom_comap, hE, h]

/-- The edge of a coCartesian 1-cell is coCartesian. -/
theorem IsCoCartesianCell.isCoCartesianEdge {e : x ⟶ y} (he : IsCoCartesianCell π e) :
    IsCoCartesianEdge p (cellEdge e) := by
  intro n σ₀ τ hτ h₀₁
  obtain ⟨V, rfl⟩ := Diagram.homEquiv.surjective σ₀
  change V.toHom ≫ p = _ at hτ
  have key : ∀ {a b} (s : Edge a b), s.edge = hornInitialEdge n → IsCoCartesianCell π (V.map s) :=
    fun s hs => he.of_cellEdge_eq ((toHom_app_edge V s).symm.trans
      ((congrArg (V.toHom.app _) hs).trans h₀₁))
  suffices h : ∃ E : Diagram (Δ[n + 2] : SSet.{max v w w'}) B,
      E.comap (Λ[n + 2, 0]).ι = V ∧ E.toHom ≫ p = τ by
    obtain ⟨E, hE, hE'⟩ := h
    exact ⟨E.toHom, (toHom_comap _ E).symm.trans (congrArg Diagram.toHom hE), hE'⟩
  match n with
  | 0 => exact IsCoCartesianCell.exists_extension_two hπ (key _
      (Subtype.ext (stdSimplex.ext _ _ fun b => by fin_cases b <;> rfl))) hτ
  | 1 =>
    obtain ⟨E, hE⟩ := IsCoCartesianCell.exists_extension_three hπ (key _
      (Subtype.ext (stdSimplex.ext _ _ fun b => by fin_cases b <;> rfl))) hτ
    exact ⟨E, hE, toHom_comp_eq_of_horn le_rfl hτ hE⟩
  | 2 =>
    obtain ⟨E, hE⟩ := IsCoCartesianCell.exists_extension_four hπ (key _
      (Subtype.ext (stdSimplex.ext _ _ fun b => by fin_cases b <;> rfl)))
    exact ⟨E, hE, toHom_comp_eq_of_horn (by omega) hτ hE⟩
  | n + 3 =>
    obtain ⟨E, hE⟩ := exists_extension_horn_of_five_le (by omega) 0 V
    exact ⟨E, hE, toHom_comp_eq_of_horn (by omega) hτ hE⟩

end

end ComparisonTheorems.TCPresentation
