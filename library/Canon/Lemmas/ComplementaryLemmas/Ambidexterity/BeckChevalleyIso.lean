import Canon.Lemmas.ComplementaryLemmas.Ambidexterity.TotalCells
import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.Lemmas.InfinityCat.EquivalencePullback
import Canon.Lemmas.InfinityCat.Stable.SquareTransfer

/-!
# The Beck–Chevalley transformation of a pullback square is invertible

Let `q : C ⟶ X` be a Beck–Chevalley fibration and `σ` a pullback square of `X` with sides
`f''`, `g`, `g''` and `f`.  The transformation `BC[σ] : f''_! g''^* ⟶ g^* f_!`, the mate of the
canonical isomorphism `g''^* f^* ≅ f''^* g^*`, is invertible.

## Main results

* `ComplementaryLemmas.exists_beckChevalley_composites`: the transformation in terms of the transports
  along the sides of the square, for any square of `X`.
* `ComplementaryLemmas.isIso_beckChevalley`: it is invertible for a pullback square.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace ComplementaryLemmas

open InfinityCat.TwoCells CartesianCells

variable {C X : SSet.{u}} {q : C ⟶ X} [InnerFibration q]

attribute [local instance] homCategoryQCat

/-- Over a thin base, a family of triangles lies over the 2-simplex that two of its sides lie
over. -/
theorem isCompositeOver_of_isThin {K E S : SSet.{u}} {p : E ⟶ S} (hS : IsThin S)
    {σ : K ⊗ Δ[2] ⟶ E} {a b c : K ⊗ Δ[1] ⟶ E} (h₂ : K ◁ stdSimplex.δ 2 ≫ σ = a)
    (h₀ : K ◁ stdSimplex.δ 0 ≫ σ = b) (h₁ : K ◁ stdSimplex.δ 1 ≫ σ = c) {t : S _⦋2⦌}
    (ha : a ≫ p = snd _ _ ≫ SSet.yonedaEquiv.symm (S.δ 2 t))
    (hb : b ≫ p = snd _ _ ≫ SSet.yonedaEquiv.symm (S.δ 0 t)) : IsCompositeOver p t a b c := by
  refine ⟨σ, hS (app_vertex_eq (i := 2) (j := 0) (by decide) ?_ ?_), h₂, h₀, h₁⟩
  · rw [← Category.assoc, h₂, ha, whiskerLeft_snd_assoc,
      InfinityCat.stdSimplex_δ_comp_yonedaEquiv_symm]
  · rw [← Category.assoc, h₀, hb, whiskerLeft_snd_assoc,
      InfinityCat.stdSimplex_δ_comp_yonedaEquiv_symm]

/-- A product of thin simplicial sets is thin. -/
theorem isThin_tensorObj {S T : SSet.{u}} (hS : IsThin S) (hT : IsThin T) : IsThin (S ⊗ T) :=
  fun _ _ _ h => CartesianMonoidalCategory.hom_ext _ _
    (hS fun v => congrArg (fun w : (S ⊗ T : SSet.{u}) _⦋0⦌ => w.1) (h v))
    (hT fun v => congrArg (fun w : (S ⊗ T : SSet.{u}) _⦋0⦌ => w.2) (h v))

/-- An equation of 2-cells as composites of the homotopies that represent them. -/
theorem exists_homotopies_of_eq {A B D D' E : SSet.QCat.{u}} {Sa : A ⟶ E} {Sb : B ⟶ E} {Sc : D ⟶ E}
    {Sd : D' ⟶ E} {G' : B ⟶ A} {L' : A ⟶ D} {L : B ⟶ D'} {G : D' ⟶ D}
    {V : B.obj ⊗ Δ[1] ⟶ D.obj} {V₀ : ι₀ ≫ V = (G' ≫ L').hom} {V₁ : ι₁ ≫ V = (L ≫ G).hom}
    {p' : A.obj ⊗ Δ[1] ⟶ E.obj} {p₀' : ι₀ ≫ p' = Sa.hom} {p₁' : ι₁ ≫ p' = (L' ≫ Sc).hom}
    {w : D'.obj ⊗ Δ[1] ⟶ E.obj} {w₀ : ι₀ ≫ w = (G ≫ Sc).hom} {w₁ : ι₁ ≫ w = Sd.hom}
    {p w' : B.obj ⊗ Δ[1] ⟶ E.obj} {p₀ : ι₀ ≫ p = Sb.hom} {p₁ : ι₁ ≫ p = (L ≫ Sd).hom}
    {w₀' : ι₀ ≫ w' = (G' ≫ Sa).hom} {w₁' : ι₁ ≫ w' = Sb.hom}
    (h : Bicategory.whiskerLeft G' (twoCell (f := Sa) (g := L' ≫ Sc) p' p₀' p₁') ≫
      (Bicategory.associator G' L' Sc).inv ≫
      Bicategory.whiskerRight (twoCell (f := G' ≫ L') (g := L ≫ G) V V₀ V₁) Sc ≫
      (Bicategory.associator L G Sc).hom ≫
      Bicategory.whiskerLeft L (twoCell (f := G ≫ Sc) (g := Sd) w w₀ w₁) =
      twoCell (f := G' ≫ Sa) (g := Sb) w' w₀' w₁' ≫ twoCell (f := Sb) (g := L ≫ Sd) p p₀ p₁) :
    ∃ (k m : B.obj ⊗ Δ[1] ⟶ E.obj) (σ₁ σ₂ σ₃ : B.obj ⊗ Δ[2] ⟶ E.obj),
      (B.obj ◁ stdSimplex.δ 2 ≫ σ₁ = w' ∧ B.obj ◁ stdSimplex.δ 0 ≫ σ₁ = p ∧
        B.obj ◁ stdSimplex.δ 1 ≫ σ₁ = k) ∧
      (B.obj ◁ stdSimplex.δ 2 ≫ σ₂ = m ∧ B.obj ◁ stdSimplex.δ 0 ≫ σ₂ = L.hom ▷ Δ[1] ≫ w ∧
        B.obj ◁ stdSimplex.δ 1 ≫ σ₂ = k) ∧
      (B.obj ◁ stdSimplex.δ 2 ≫ σ₃ = G'.hom ▷ Δ[1] ≫ p' ∧
        B.obj ◁ stdSimplex.δ 0 ≫ σ₃ = V ≫ Sc.hom ∧ B.obj ◁ stdSimplex.δ 1 ≫ σ₃ = m) := by
  have a₀ : ι₀ ≫ G'.hom ▷ Δ[1] ≫ p' = (G' ≫ Sa).hom := by
    rw [ι₀_comp_assoc, p₀']; rfl
  have a₁ : ι₁ ≫ G'.hom ▷ Δ[1] ≫ p' = (G' ≫ L' ≫ Sc).hom := by
    rw [ι₁_comp_assoc, p₁']; rfl
  have b₀ : ι₀ ≫ V ≫ Sc.hom = ((G' ≫ L') ≫ Sc).hom := by
    rw [← Category.assoc, V₀]; rfl
  have b₁ : ι₁ ≫ V ≫ Sc.hom = ((L ≫ G) ≫ Sc).hom := by
    rw [← Category.assoc, V₁]; rfl
  have c₀ : ι₀ ≫ L.hom ▷ Δ[1] ≫ w = (L ≫ G ≫ Sc).hom := by
    rw [ι₀_comp_assoc, w₀]; rfl
  have c₁ : ι₁ ≫ L.hom ▷ Δ[1] ≫ w = (L ≫ Sd).hom := by
    rw [ι₁_comp_assoc, w₁]; rfl
  have h₁ := whiskerLeft_twoCell (f := Sa) (g := L' ≫ Sc) p' p₀' p₁' G' a₀ a₁
  have h₂ := twoCell_whiskerRight (f := G' ≫ L') (g := L ≫ G) V V₀ V₁ Sc b₀ b₁
  have h₃ := whiskerLeft_twoCell (f := G ≫ Sc) (g := Sd) w w₀ w₁ L c₀ c₁
  have h₄ : (Bicategory.associator G' L' Sc).inv ≫
      twoCell (f := (G' ≫ L') ≫ Sc) (g := (L ≫ G) ≫ Sc) _ b₀ b₁ =
      twoCell (f := G' ≫ L' ≫ Sc) (g := (L ≫ G) ≫ Sc) _ b₀ b₁ :=
    (congrArg (· ≫ _) (congrArg Iso.inv (Bicategory.Strict.associator_eqToIso G' L' Sc))).trans
      (eqToHom_comp_twoCell _ _ _ (Category.assoc G' L' Sc).symm _)
  have h₅ : (Bicategory.associator L G Sc).hom ≫
      twoCell (f := L ≫ G ≫ Sc) (g := L ≫ Sd) _ c₀ c₁ =
      twoCell (f := (L ≫ G) ≫ Sc) (g := L ≫ Sd) _ c₀ c₁ :=
    (congrArg (· ≫ _) (congrArg Iso.hom (Bicategory.Strict.associator_eqToIso L G Sc))).trans
      (eqToHom_comp_twoCell _ _ _ (Category.assoc L G Sc) _)
  rw [h₁, h₂, h₃, h₅] at h
  obtain ⟨m, m₀, m₁, hm⟩ := exists_twoCell_eq
    (twoCell (f := G' ≫ Sa) (g := G' ≫ L' ≫ Sc) _ a₀ a₁ ≫
      twoCell (f := G' ≫ L' ≫ Sc) (g := (L ≫ G) ≫ Sc) _ b₀ b₁)
  obtain ⟨k, k₀, k₁, hk⟩ := exists_twoCell_eq
    (twoCell (f := G' ≫ Sa) (g := Sb) w' w₀' w₁' ≫ twoCell (f := Sb) (g := L ≫ Sd) p p₀ p₁)
  have hmk : twoCell m m₀ m₁ ≫ twoCell (f := (L ≫ G) ≫ Sc) (g := L ≫ Sd) _ c₀ c₁ =
      twoCell k k₀ k₁ := by
    rw [hk, ← h, hm]
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      ((congrArg (· ≫ _) h₄.symm).trans (Category.assoc _ _ _)))
  obtain ⟨σ₁, hσ₁⟩ := (twoCell_comp_twoCell_iff _ _ _ _ _ _ _ _ _).1 hk.symm
  obtain ⟨σ₂, hσ₂⟩ := (twoCell_comp_twoCell_iff _ _ _ _ _ _ _ _ _).1 hmk
  obtain ⟨σ₃, hσ₃⟩ := (twoCell_comp_twoCell_iff _ _ _ _ _ _ _ _ _).1 hm.symm
  exact ⟨k, m, σ₁, σ₂, σ₃, hσ₁, hσ₂, hσ₃⟩

/-- The edges and vertices of a 2-simplex whose image is known. -/
theorem app_edges_of_compStruct {B : SSet.{u}} {s : B ⟶ X} {a b c : B _⦋0⦌} {e₁ : SSet.Edge a b}
    {e₂ : SSet.Edge b c} {e₃ : SSet.Edge a c} (t : SSet.Edge.CompStruct e₁ e₂ e₃)
    {x₀ x₁ x₂ : X _⦋0⦌} {f₁ : SSet.Edge x₀ x₁} {f₂ : SSet.Edge x₁ x₂} {f₃ : SSet.Edge x₀ x₂}
    {τ : SSet.Edge.CompStruct f₁ f₂ f₃} (h : s.app _ t.simplex = τ.simplex) :
    (s.app _ e₁.edge = f₁.edge ∧ s.app _ e₂.edge = f₂.edge ∧ s.app _ e₃.edge = f₃.edge) ∧
      s.app _ a = x₀ ∧ s.app _ b = x₁ ∧ s.app _ c = x₂ := by
  have key (i : Fin 3) : s.app _ (B.δ i t.simplex) = X.δ i τ.simplex := by
    rw [← h]
    exact δ_naturality_apply s i _
  have h₁ : s.app _ e₁.edge = f₁.edge := by
    rw [← t.d₂, ← τ.d₂]
    exact key 2
  have h₂ : s.app _ e₂.edge = f₂.edge := by
    rw [← t.d₀, ← τ.d₀]
    exact key 0
  refine ⟨⟨h₁, h₂, by rw [← t.d₁, ← τ.d₁]; exact key 1⟩, ?_, ?_, ?_⟩
  · rw [← e₁.src_eq, δ_naturality_apply, h₁, f₁.src_eq]
  · rw [← e₁.tgt_eq, δ_naturality_apply, h₁, f₁.tgt_eq]
  · rw [← e₂.tgt_eq, δ_naturality_apply, h₂, f₂.tgt_eq]

omit [InnerFibration q] in
/-- A composite of families of edges is one at each member. -/
theorem IsCompositeOver.exists_simplex {K : SSet.{u}} {t : X _⦋2⦌} {a b c : K ⊗ Δ[1] ⟶ C}
    (h : IsCompositeOver q t a b c) (k : K _⦋0⦌) : ∃ T : C _⦋2⦌, q.app _ T = t ∧
      C.δ 2 T = SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ a) ∧
      C.δ 0 T = SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ b) ∧
      C.δ 1 T = SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ c) := by
  obtain ⟨σ, hσ, rfl, rfl, rfl⟩ := h
  have key (i : Fin 3) : C.δ i (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[2]) ≫ σ)) =
      SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ K ◁ stdSimplex.δ i ≫ σ) := by
    rw [reassoc_of% (InfinityCat.lift_const_comp_whiskerLeft_δ k i),
      SSet.stdSimplex.yonedaEquiv_δ_comp]
  refine ⟨SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[2]) ≫ σ), ?_, key 2, key 0, key 1⟩
  rw [← SSet.yonedaEquiv_comp, Category.assoc, hσ, lift_snd_assoc, Category.id_comp,
    Equiv.apply_symm_apply]

omit [InnerFibration q] in
/-- The Beck–Chevalley property in terms of three 2-simplices. -/
theorem isInvertibleEdge_of_isBeckChevalleyFibrationFor
    {squares : ∀ ⦃x'' x y'' y : X _⦋0⦌⦄ ⦃f'' : SSet.Edge x'' y''⦄
      ⦃g : SSet.Edge y'' y⦄ ⦃g'' : SSet.Edge x'' x⦄ ⦃f : SSet.Edge x y⦄ ⦃h : SSet.Edge x'' y⦄,
      SSet.Edge.CompStruct f'' g h → SSet.Edge.CompStruct g'' f h → Prop}
    (hq : IsBeckChevalleyFibrationFor q squares) {x'' x y'' y : X _⦋0⦌} {f'' : SSet.Edge x'' y''}
    {g : SSet.Edge y'' y} {g'' : SSet.Edge x'' x} {f : SSet.Edge x y} {h : SSet.Edge x'' y}
    {τ₁ : SSet.Edge.CompStruct f'' g h} {τ₂ : SSet.Edge.CompStruct g'' f h} (hσ : squares τ₁ τ₂)
    {T₁ T₂ T₃ : C _⦋2⦌} (h₁₂ : C.δ 1 T₁ = C.δ 1 T₂) (h₂₃ : C.δ 2 T₂ = C.δ 1 T₃)
    (ha : SSet.IsCartesianEdge q (C.δ 2 T₁)) (hb' : IsCocartesianEdge q (C.δ 0 T₁))
    (ha' : SSet.IsCartesianEdge q (C.δ 0 T₂)) (hb : IsCocartesianEdge q (C.δ 2 T₃))
    (hT₁ : q.app _ T₁ = τ₂.simplex) (hT₂ : q.app _ T₂ = τ₁.simplex)
    (hT₃ : q.app _ T₃ = X.σ 1 f''.edge) :
    InfinityCat.IsInvertibleEdge (SSet.Edge.mk' (C.δ 0 T₃)) := by
  have e₀ (T : C _⦋2⦌) : C.δ 1 (C.δ 0 T) = C.δ 0 (C.δ 2 T) :=
    (δ_comp_δ_apply (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide) T).symm
  have e₁ (T : C _⦋2⦌) : C.δ 0 (C.δ 1 T) = C.δ 0 (C.δ 0 T) :=
    δ_comp_δ_apply (i := (0 : Fin 2)) (j := (0 : Fin 2)) le_rfl T
  have e₂ (T : C _⦋2⦌) : C.δ 1 (C.δ 2 T) = C.δ 1 (C.δ 1 T) :=
    δ_comp_δ_apply (i := (1 : Fin 2)) (j := (1 : Fin 2)) le_rfl T
  have hs : C.δ 1 (C.δ 2 T₂) = C.δ 1 (C.δ 2 T₁) := by rw [e₂, ← h₁₂, e₂]
  let v : SSet.Edge (C.δ 0 (C.δ 2 T₃)) (C.δ 1 (C.δ 0 T₂)) :=
    SSet.Edge.mk (C.δ 0 T₃) (e₀ T₃) (by rw [← e₁, ← h₂₃, e₀])
  obtain ⟨I⟩ := hq.2.2.2 τ₁ τ₂ hσ (v := v)
    (SSet.Edge.CompStruct.mk (e₀₁ := SSet.Edge.mk (C.δ 2 T₁) rfl rfl)
      (e₁₂ := SSet.Edge.mk (C.δ 0 T₁) (e₀ T₁) rfl)
      (e₀₂ := SSet.Edge.mk (C.δ 1 T₁) (e₂ T₁).symm (e₁ T₁)) T₁ rfl rfl rfl)
    (SSet.Edge.CompStruct.mk (e₀₁ := SSet.Edge.mk (C.δ 2 T₂) hs (e₀ T₂).symm)
      (e₁₂ := SSet.Edge.mk (C.δ 0 T₂) rfl (by rw [← e₁, ← h₁₂, e₁])) T₂ rfl rfl h₁₂.symm)
    (SSet.Edge.CompStruct.mk
      (e₀₁ := SSet.Edge.mk (C.δ 2 T₃) (by rw [e₂, ← h₂₃, hs]) rfl) T₃ rfl rfl h₂₃.symm)
    ha hb' ha' hb hT₁ hT₂ hT₃
  exact InfinityCat.isInvertibleEdge_of_edge_eq (f := v) rfl
    ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

section Square

variable {x'' x y'' y : X _⦋0⦌} {f'' : SSet.Edge x'' y''} {g : SSet.Edge y'' y}
  {g'' : SSet.Edge x'' x} {f : SSet.Edge x y} {h : SSet.Edge x'' y}
  {τ₁ : SSet.Edge.CompStruct f'' g h} {τ₂ : SSet.Edge.CompStruct g'' f h}
  {F'' : FiberAdjunction q f''} {G : FiberAdjunction q g} {G'' : FiberAdjunction q g''}
  {F : FiberAdjunction q f} {H : FiberAdjunction q h} {φ₁ : H.pull ≅ G.pull ≫ F''.pull}
  {φ₂ : H.pull ≅ F.pull ≫ G''.pull}

/-- The Beck–Chevalley transformation is the class of a homotopy that joins the coCartesian
transports along `f''` and `f` to the Cartesian transports along `g''` and `g`. -/
theorem exists_beckChevalley_composites (hφ₁ : IsPullbackComparison τ₁ F'' G H φ₁.hom)
    (hφ₂ : IsPullbackComparison τ₂ G'' F H φ₂.hom) :
    ∃ (V : fiber q x ⊗ Δ[1] ⟶ fiber q y'') (k w : fiber q x ⊗ Δ[1] ⟶ C),
      IsHomotopyClass V (CatEnrichedOrdinary.Hom.base
        ((Bicategory.mateEquiv F.adj F''.adj).symm (φ₂.inv ≫ φ₁.hom))) ∧
      IsCompositeOver q τ₂.simplex G''.pullHomotopy F.pushHomotopy k ∧
      IsCompositeOver q τ₁.simplex w (F.push.hom ▷ Δ[1] ≫ G.pullHomotopy) k ∧
      IsCompositeOver q (X.σ 1 f''.edge) (G''.pull.hom ▷ Δ[1] ≫ F''.pushHomotopy)
        (V ≫ pullback.fst _ _) w := by
  have := ChainColimit.quasicategory_stdSimplex.{u} 1
  have := InfinityCat.quasicategory_tensorObj.{u} Δ[1] Δ[1]
  obtain ⟨s, hs₁, hs₂⟩ := InfinityCat.exists_square_map τ₁ τ₂
  obtain ⟨⟨hf'', hg, hh⟩, hx'', hy'', hy⟩ :=
    app_edges_of_compStruct (SSet.unitSquareTriangle 0 1) hs₁
  obtain ⟨⟨hg'', hf, -⟩, -, hx, -⟩ := app_edges_of_compStruct (SSet.unitSquareTriangle 1 0) hs₂
  have key₁ := hφ₁.comp_pullCell (hv := hx'') (hv' := hy'') (hv'' := hy) F'' G H
    (SSet.unitSquareTriangle 0 1) hs₁ hf'' hg hh
  have key₂ := hφ₂.comp_pullCell (hv := hx'') (hv' := hx) (hv'' := hy) G'' F H
    (SSet.unitSquareTriangle 1 0) hs₂ hg'' hf hh
  have key := mate_transport F.adj F''.adj _ (homEquiv₁_pushCell hx hy F hf)
    (homEquiv₁_pushCell hx'' hy'' F'' hf'') (inv_comp_hom_transport φ₁ φ₂ key₁ key₂)
  obtain ⟨V, V₀, V₁, hV⟩ := exists_twoCell_eq
    ((Bicategory.mateEquiv F.adj F''.adj).symm (φ₂.inv ≫ φ₁.hom))
  rw [← hV] at key
  obtain ⟨k, m, σ₁, σ₂, σ₃, h₁, h₂, h₃⟩ := exists_homotopies_of_eq key
  have hthin := isThin_tensorObj (isThin_stdSimplex.{u} 1) (isThin_stdSimplex.{u} 1)
  have hc₁ := isCompositeOver_of_isThin (p := pullback.snd q s) hthin h₁.1 h₁.2.1 h₁.2.2
    (t := (SSet.unitSquareTriangle 1 0).simplex)
    (by rw [(SSet.unitSquareTriangle 1 0).d₂]; exact pullback.lift_snd _ _ _)
    (by rw [(SSet.unitSquareTriangle 1 0).d₀]; exact pullback.lift_snd _ _ _)
  have hc₃ := isCompositeOver_of_isThin (p := pullback.snd q s) hthin h₃.1 h₃.2.1 h₃.2.2
    (t := (Δ[1] ⊗ Δ[1] : SSet.{u}).σ 1 (SSet.unitSquareEdge 0 0 0 1).edge)
    (by
      rw [Category.assoc, liftHomotopy, pullback.lift_snd, whiskerRight_snd_assoc]
      exact congrArg (fun e => snd _ _ ≫ SSet.yonedaEquiv.symm e) (δ_comp_σ_succ_apply 1 _).symm)
    (by
      rw [δ_zero_σ_one, (SSet.unitSquareEdge 0 0 0 1).tgt_eq, yonedaEquiv_symm_σ_zero,
        Category.assoc, fiberIncl_snd, comp_const, comp_const])
  have hm := hc₃.comp_eq.2.2
  have hc₂ := isCompositeOver_of_isThin (p := pullback.snd q s) hthin h₂.1 h₂.2.1 h₂.2.2
    (t := (SSet.unitSquareTriangle 0 1).simplex)
    (by
      rw [hm, δ_one_σ_one]
      exact congrArg (fun e => snd _ _ ≫ SSet.yonedaEquiv.symm e)
        (SSet.unitSquareTriangle 0 1).d₂.symm)
    (by
      rw [Category.assoc, liftHomotopy, pullback.lift_snd, whiskerRight_snd_assoc]
      exact congrArg (fun e => snd _ _ ≫ SSet.yonedaEquiv.symm e)
        (SSet.unitSquareTriangle 0 1).d₀.symm)
  replace hc₁ := hc₁.comp_fst
  replace hc₂ := hc₂.comp_fst
  replace hc₃ := hc₃.comp_fst
  rw [hs₂] at hc₁
  rw [hs₁] at hc₂
  refine ⟨V, k ≫ pullback.fst _ _, m ≫ pullback.fst _ _,
    (isHomotopyClass_iff _ _).2 ⟨V₀, V₁, hV⟩, ?_, ?_, ?_⟩
  · simpa only [liftHomotopy, pullback.lift_fst] using hc₁
  · simpa only [liftHomotopy, pullback.lift_fst, Category.assoc] using hc₂
  · rw [σ_naturality_apply, hf''] at hc₃
    simpa only [liftHomotopy, pullback.lift_fst, Category.assoc, fiberIncl_fst] using hc₃

/-- The Beck–Chevalley transformation of a square is invertible if the fibration has the
Beck–Chevalley property for the square. -/
theorem isIso_beckChevalley_of {squares : ∀ ⦃x'' x y'' y : X _⦋0⦌⦄ ⦃f'' : SSet.Edge x'' y''⦄
      ⦃g : SSet.Edge y'' y⦄ ⦃g'' : SSet.Edge x'' x⦄ ⦃f : SSet.Edge x y⦄ ⦃h : SSet.Edge x'' y⦄,
      SSet.Edge.CompStruct f'' g h → SSet.Edge.CompStruct g'' f h → Prop}
    (hq : IsBeckChevalleyFibrationFor q squares) (hσ : squares τ₁ τ₂)
    (hφ₁ : IsPullbackComparison τ₁ F'' G H φ₁.hom) (hφ₂ : IsPullbackComparison τ₂ G'' F H φ₂.hom) :
    IsIso ((Bicategory.mateEquiv F.adj F''.adj).symm (φ₂.inv ≫ φ₁.hom)) := by
  obtain ⟨V, k, w, hV, h₁, h₂, h₃⟩ := exists_beckChevalley_composites hφ₁ hφ₂
  obtain ⟨V₀, V₁, hV'⟩ := (isHomotopyClass_iff _ _).1 hV
  rw [← hV']
  refine isIso_twoCell (f := G''.pull ≫ F''.push) (g := F.push ≫ G.pull) V V₀ V₁ fun c => ?_
  obtain ⟨T₁, hT₁, a₁, b₁, c₁⟩ := h₁.exists_simplex c
  obtain ⟨T₂, hT₂, a₂, b₂, c₂⟩ := h₂.exists_simplex c
  obtain ⟨T₃, hT₃, a₃, b₃, c₃⟩ := h₃.exists_simplex c
  refine InfinityCat.isInvertibleEdge_of_isPullback (IsPullback.of_hasPullback q (SSet.const y''))
    _ ?_ (s := stdSimplex.obj₀Equiv.symm 0)
    (SSet.stdSimplex.ext _ _ fun i => Subsingleton.elim (α := Fin 1) _ _)
  refine InfinityCat.isInvertibleEdge_of_edge_eq (f := SSet.Edge.mk' (C.δ 0 T₃)) ?_
    (isInvertibleEdge_of_isBeckChevalleyFibrationFor hq hσ (c₁.trans c₂.symm) (a₂.trans c₃.symm)
      (by rw [a₁]; exact G''.pullHomotopy_cartesian c)
      (by rw [b₁]; exact F.pushHomotopy_cocartesian c)
      (by rw [b₂, component_whiskerRight]; exact G.pullHomotopy_cartesian _)
      (by rw [a₃, component_whiskerRight]; exact F''.pushHomotopy_cocartesian _) hT₁ hT₂ hT₃)
  refine b₃.trans ?_
  rw [← Category.assoc, SSet.yonedaEquiv_comp]
  rfl

/-- The Beck–Chevalley transformation of a pullback square is invertible. -/
theorem isIso_beckChevalley (hq : IsBeckChevalleyFibration q) (hσ : IsPullbackSquare τ₁ τ₂)
    (hφ₁ : IsPullbackComparison τ₁ F'' G H φ₁.hom) (hφ₂ : IsPullbackComparison τ₂ G'' F H φ₂.hom) :
    IsIso ((Bicategory.mateEquiv F.adj F''.adj).symm (φ₂.inv ≫ φ₁.hom)) :=
  isIso_beckChevalley_of hq hσ hφ₁ hφ₂

end Square

end ComplementaryLemmas
