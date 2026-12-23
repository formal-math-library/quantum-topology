import Canon.Lemmas.ComplementaryLemmas.Ambidexterity.BeckChevalleyIso
import Canon.Lemmas.InfinityCat.ComparisonMap
import Canon.Lemmas.InfinityCat.PullbackHomotopyIndex

/-!
# Fibrations with invertible Beck–Chevalley transformations

Let `q : C ⟶ X` be an inner fibration with functors `f_! ⊣ f^*` between its fibres for every edge
`f` of `X`.  If the Beck–Chevalley transformations of the pullback squares are invertible, then `q`
is a Beck–Chevalley fibration.

## Main results

* `ComplementaryLemmas.isBeckChevalleyFibration_of_isIso`.
-/

universe u v

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace ComplementaryLemmas

open InfinityCat InfinityCat.TwoCells CartesianCells

attribute [local instance] homCategoryQCat

/-- Two morphisms to one object through which the morphisms factor uniquely have isomorphic
sources. -/
theorem exists_iso_comp_eq {H : Type u} [Category.{v} H] {a b c : H} {f : a ⟶ c} {g : b ⟶ c}
    (h₁ : Function.Bijective fun m : a ⟶ a => m ≫ f)
    (h₂ : Function.Bijective fun m : b ⟶ a => m ≫ f)
    (h₃ : Function.Bijective fun m : a ⟶ b => m ≫ g)
    (h₄ : Function.Bijective fun m : b ⟶ b => m ≫ g) : ∃ θ : a ≅ b, θ.hom ≫ g = f := by
  obtain ⟨m, hm⟩ := h₃.2 f
  obtain ⟨n, hn⟩ := h₂.2 g
  dsimp only at hm hn
  exact ⟨⟨m, n, h₁.1 (by simp [hn, hm]), h₄.1 (by simp [hn, hm])⟩, hm⟩

/-- Two morphisms from one object through which the morphisms factor uniquely have isomorphic
targets. -/
theorem exists_comp_iso_eq {H : Type u} [Category.{v} H] {a b c : H} {f : c ⟶ a} {g : c ⟶ b}
    (h₁ : Function.Bijective fun m : a ⟶ a => f ≫ m)
    (h₂ : Function.Bijective fun m : a ⟶ b => f ≫ m)
    (h₃ : Function.Bijective fun m : b ⟶ a => g ≫ m)
    (h₄ : Function.Bijective fun m : b ⟶ b => g ≫ m) : ∃ θ : a ≅ b, f ≫ θ.hom = g := by
  obtain ⟨m, hm⟩ := h₂.2 g
  obtain ⟨n, hn⟩ := h₃.2 f
  dsimp only at hm hn
  exact ⟨⟨m, n, h₁.1 (by simp [reassoc_of% hm, hn]), h₄.1 (by simp [reassoc_of% hn, hm])⟩, hm⟩

section Thin

variable {E S : SSet.{u}} [Quasicategory E] [Quasicategory S] {p : E ⟶ S}

/-- The point as a quasicategory. -/
noncomputable def pointQCat : SSet.QCat.{u} := ⟨Δ[0], quasicategory_stdSimplex 0⟩

/-- A vertex as a functor from the point. -/
noncomputable def edgeCellEnd (x : E _⦋0⦌) : pointQCat ⟶ (⟨E, inferInstance⟩ : SSet.QCat.{u}) :=
  ObjectProperty.homMk (SSet.const x)

/-- An edge as a 2-morphism. -/
noncomputable def edgeCell {x y : E _⦋0⦌} (e : SSet.Edge x y) : edgeCellEnd x ⟶ edgeCellEnd y :=
  twoCell (snd _ _ ≫ SSet.yonedaEquiv.symm e.edge) (ι₀_snd_edge e) (ι₁_snd_edge e)

omit [Quasicategory E] in
/-- The component of the constant homotopy of an edge. -/
theorem component_snd {K : SSet.{u}} (k : K _⦋0⦌) (e : E _⦋1⦌) :
    SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ snd _ _ ≫ SSet.yonedaEquiv.symm e) = e := by
  rw [lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply]

/-- A 2-simplex composes its edges. -/
theorem edgeCell_comp {x y z : E _⦋0⦌} {e₁ : SSet.Edge x y} {e₂ : SSet.Edge y z}
    {e₃ : SSet.Edge x z} (t : SSet.Edge.CompStruct e₁ e₂ e₃) :
    edgeCell e₁ ≫ edgeCell e₂ = edgeCell e₃ := by
  have face {K : SSet.{u}} (i : Fin 3) : K ◁ stdSimplex.δ i ≫ snd _ _ ≫
      SSet.yonedaEquiv.symm t.simplex = snd _ _ ≫ SSet.yonedaEquiv.symm (E.δ i t.simplex) := by
    rw [whiskerLeft_snd_assoc, InfinityCat.stdSimplex_δ_comp_yonedaEquiv_symm]
  exact (twoCell_comp_twoCell_iff _ _ _ _ _ _ _ _ _).2
    ⟨snd _ _ ≫ SSet.yonedaEquiv.symm t.simplex, (face 2).trans (by rw [t.d₂]),
      (face 0).trans (by rw [t.d₀]), (face 1).trans (by rw [t.d₁])⟩

/-- An edge is invertible exactly if its 2-morphism is. -/
theorem isIso_edgeCell_iff {x y : E _⦋0⦌} (e : SSet.Edge x y) :
    IsIso (edgeCell e) ↔ InfinityCat.IsInvertibleEdge e := by
  refine ⟨fun (_ : IsIso (twoCell _ _ _)) => ?_, fun h => ?_⟩
  · have h := isInvertibleTransformation_of_isIso_twoCell (f := edgeCellEnd x)
      (g := edgeCellEnd y) _ (ι₀_snd_edge e) (ι₁_snd_edge e) (stdSimplex.obj₀Equiv.symm 0)
    exact isInvertibleEdge_of_edge_eq (component_snd _ e.edge) h
  · exact isIso_twoCell _ _ _ fun k =>
      isInvertibleEdge_of_edge_eq (component_snd k e.edge).symm h

omit [Quasicategory E] [Quasicategory S] in
/-- Vertices over one vertex are constant maps over one map. -/
theorem below_const {K : SSet.{u}} {x y : E _⦋0⦌} (h : p.app _ x = p.app _ y) :
    Below ((SSet.const x : K ⟶ E) ≫ p) (SSet.const y ≫ p) :=
  Below.of_eq (by rw [const_comp, const_comp, h])

/-- Morphisms to the end of a Cartesian edge factor uniquely. -/
theorem bijective_comp_edgeCell (hS : IsThin S) (hp : InnerFibration p) {x y z : E _⦋0⦌}
    (e : SSet.Edge y z) (he : SSet.IsCartesianEdge p e.edge) (h : p.app _ x = p.app _ y) :
    Function.Bijective fun m : edgeCellEnd x ⟶ edgeCellEnd y => m ≫ edgeCell e :=
  bijective_comp_of_cartesian hS hp _ _ _ (fun k => by rwa [component_snd]) (below_const h)

/-- Morphisms from the start of a coCartesian edge factor uniquely. -/
theorem bijective_edgeCell_comp (hS : IsThin S) (hp : InnerFibration p) {x y z : E _⦋0⦌}
    (e : SSet.Edge x y) (he : SSet.IsCocartesianEdge p e.edge) (h : p.app _ y = p.app _ z) :
    Function.Bijective fun m : edgeCellEnd y ⟶ edgeCellEnd z => edgeCell e ≫ m :=
  bijective_comp_of_coCartesian hS hp _ _ _ (fun k => by
    rw [component_snd]
    intro n σ τ hτ hσ
    obtain ⟨⟨l⟩⟩ := he n σ τ hσ ⟨hτ⟩
    exact ⟨l.l, l.fac_left, l.fac_right⟩) (below_const h)

/-- A morphism is determined by its composite with a Cartesian edge. -/
theorem eq_of_comp_edgeCell_eq (hS : IsThin S) (hp : InnerFibration p) {x y z : E _⦋0⦌}
    {e : SSet.Edge y z} (he : SSet.IsCartesianEdge p e.edge) {m m' : edgeCellEnd x ⟶ edgeCellEnd y}
    (h : m ≫ edgeCell e = m' ≫ edgeCell e) : m = m' :=
  eq_of_comp_eq_of_cartesian hS hp _ _ _ (fun k => by rwa [component_snd]) h

variable {c'' c d e e' c₀'' d₀ e₀ e₀' : E _⦋0⦌}

/-- Take two diagrams of the shape of the Beck–Chevalley property over one square in a thin base. If
the comparison edge `v₀` of one of them is invertible, then so is that of the other, `v`. -/
theorem isInvertibleEdge_of_isThin (hS : IsThin S) (hp : InnerFibration p)
    {a : SSet.Edge c'' c} {b' : SSet.Edge c d} {a' : SSet.Edge e' d} {b : SSet.Edge c'' e}
    {v : SSet.Edge e e'} {w : SSet.Edge c'' e'} {k : SSet.Edge c'' d}
    (T₁ : SSet.Edge.CompStruct a b' k) (T₂ : SSet.Edge.CompStruct w a' k)
    (T₃ : SSet.Edge.CompStruct b v w) {a₀ : SSet.Edge c₀'' c} {b₀' : SSet.Edge c d₀}
    {a₀' : SSet.Edge e₀' d₀} {b₀ : SSet.Edge c₀'' e₀} {v₀ : SSet.Edge e₀ e₀'}
    {w₀ : SSet.Edge c₀'' e₀'} {k₀ : SSet.Edge c₀'' d₀} (T₀₁ : SSet.Edge.CompStruct a₀ b₀' k₀)
    (T₀₂ : SSet.Edge.CompStruct w₀ a₀' k₀) (T₀₃ : SSet.Edge.CompStruct b₀ v₀ w₀)
    (ha : SSet.IsCartesianEdge p a.edge) (ha₀ : SSet.IsCartesianEdge p a₀.edge)
    (ha' : SSet.IsCartesianEdge p a'.edge) (ha₀' : SSet.IsCartesianEdge p a₀'.edge)
    (hb : SSet.IsCocartesianEdge p b.edge) (hb₀ : SSet.IsCocartesianEdge p b₀.edge)
    (hb' : SSet.IsCocartesianEdge p b'.edge) (hb₀' : SSet.IsCocartesianEdge p b₀'.edge)
    (hc'' : p.app _ c'' = p.app _ c₀'') (hd : p.app _ d = p.app _ d₀)
    (he : p.app _ e = p.app _ e₀) (he' : p.app _ e' = p.app _ e₀') (hee' : p.app _ e = p.app _ e')
    (hv₀ : InfinityCat.IsInvertibleEdge v₀) : InfinityCat.IsInvertibleEdge v := by
  have cart {x y z : E _⦋0⦌} (f : SSet.Edge y z) (hf : SSet.IsCartesianEdge p f.edge) :=
    bijective_comp_edgeCell (x := x) hS hp f hf
  have cocart {x y z : E _⦋0⦌} (f : SSet.Edge x y) (hf : SSet.IsCocartesianEdge p f.edge) :=
    bijective_edgeCell_comp (z := z) hS hp f hf
  obtain ⟨θ, hθ⟩ := exists_iso_comp_eq (cart a ha rfl) (cart a ha hc''.symm) (cart a₀ ha₀ hc'')
    (cart a₀ ha₀ rfl)
  obtain ⟨φ, hφ⟩ := exists_comp_iso_eq (cocart b' hb' rfl) (cocart b' hb' hd)
    (cocart b₀' hb₀' hd.symm) (cocart b₀' hb₀' rfl)
  have hφ' {x : E _⦋0⦌} (h : p.app _ x = p.app _ e') :
      Function.Bijective fun m : edgeCellEnd x ⟶ edgeCellEnd e' => m ≫ edgeCell a' ≫ φ.hom := by
    simpa [Function.comp_def] using φ.homToEquiv.bijective.comp (cart a' ha' h)
  have hθ' {x : E _⦋0⦌} (h : p.app _ e₀ = p.app _ x) :
      Function.Bijective fun m : edgeCellEnd e₀ ⟶ edgeCellEnd x => (θ.hom ≫ edgeCell b₀) ≫ m := by
    simpa [Function.comp_def] using θ.symm.homFromEquiv.bijective.comp (cocart b₀ hb₀ h)
  obtain ⟨ε, hε⟩ := exists_comp_iso_eq (cocart b hb rfl) (cocart b hb he) (hθ' he.symm) (hθ' rfl)
  obtain ⟨ε', hε'⟩ := exists_iso_comp_eq (hφ' rfl) (hφ' he'.symm) (cart a₀' ha₀' he')
    (cart a₀' ha₀' rfl)
  have := (isIso_edgeCell_iff v₀).2 hv₀
  have key : edgeCell v ≫ ε'.hom = ε.hom ≫ edgeCell v₀ := by
    refine (cocart b hb (hee'.trans he')).1 (eq_of_comp_edgeCell_eq hS hp ha₀' ?_)
    simp only [Category.assoc]
    rw [hε', reassoc_of% hε, ← Category.assoc (edgeCell b), edgeCell_comp T₃,
      reassoc_of% edgeCell_comp T₂, ← edgeCell_comp T₁, Category.assoc, hφ,
      reassoc_of% edgeCell_comp T₀₃, edgeCell_comp T₀₂, ← edgeCell_comp T₀₁, reassoc_of% hθ]
  rw [← isIso_edgeCell_iff, show edgeCell v = ε.hom ≫ edgeCell v₀ ≫ ε'.inv by
    rw [← reassoc_of% key, Iso.hom_inv_id, Category.comp_id]]
  infer_instance

end Thin

/-! ### Simplices of a pullback -/

section Lift

variable {C X B : SSet.{u}} {q : C ⟶ X} {s : B ⟶ X}

open InfinityCat (pullback_simplex_ext)
open SSet.ArrowVertex

/-- An edge of `C` and one of `B` over one edge of `X`. -/
noncomputable def liftEdge {x y : C _⦋0⦌} {u v : B _⦋0⦌} (e : SSet.Edge x y) (t : SSet.Edge u v)
    (h : q.app _ e.edge = s.app _ t.edge) (hx : q.app _ x = s.app _ u)
    (hy : q.app _ y = s.app _ v) :
    SSet.Edge (pullbackSimplex (f := q) (g := s) x u hx) (pullbackSimplex y v hy) :=
  SSet.Edge.mk (pullbackSimplex e.edge t.edge h)
    (pullback_simplex_ext
      (by rw [δ_naturality_apply, fst_pullbackSimplex, fst_pullbackSimplex, e.src_eq])
      (by rw [δ_naturality_apply, snd_pullbackSimplex, snd_pullbackSimplex, t.src_eq]))
    (pullback_simplex_ext
      (by rw [δ_naturality_apply, fst_pullbackSimplex, fst_pullbackSimplex, e.tgt_eq])
      (by rw [δ_naturality_apply, snd_pullbackSimplex, snd_pullbackSimplex, t.tgt_eq]))

/-- The edge of `C`. -/
theorem fst_liftEdge {x y : C _⦋0⦌} {u v : B _⦋0⦌} (e : SSet.Edge x y) (t : SSet.Edge u v)
    (h : q.app _ e.edge = s.app _ t.edge) (hx : q.app _ x = s.app _ u)
    (hy : q.app _ y = s.app _ v) :
    (pullback.fst q s).app _ (liftEdge e t h hx hy).edge = e.edge :=
  fst_pullbackSimplex _ _ h

/-- A 2-simplex of `C` and one of `B` over one 2-simplex of `X`. -/
theorem nonempty_compStruct_liftEdge {x y z : C _⦋0⦌} {u v w : B _⦋0⦌} {e₁ : SSet.Edge x y}
    {e₂ : SSet.Edge y z} {e₃ : SSet.Edge x z} {t₁ : SSet.Edge u v} {t₂ : SSet.Edge v w}
    {t₃ : SSet.Edge u w} (T : SSet.Edge.CompStruct e₁ e₂ e₃) (t : SSet.Edge.CompStruct t₁ t₂ t₃)
    (h : q.app _ T.simplex = s.app _ t.simplex) (hx : q.app _ x = s.app _ u)
    (hy : q.app _ y = s.app _ v) (hz : q.app _ z = s.app _ w)
    (h₁ : q.app _ e₁.edge = s.app _ t₁.edge) (h₂ : q.app _ e₂.edge = s.app _ t₂.edge)
    (h₃ : q.app _ e₃.edge = s.app _ t₃.edge) :
    Nonempty (SSet.Edge.CompStruct (liftEdge e₁ t₁ h₁ hx hy) (liftEdge e₂ t₂ h₂ hy hz)
      (liftEdge e₃ t₃ h₃ hx hz)) := by
  refine ⟨SSet.Edge.CompStruct.mk (pullbackSimplex T.simplex t.simplex h) ?_ ?_ ?_⟩ <;>
  refine pullback_simplex_ext ?_ ?_ <;>
  simp only [liftEdge, SSet.Edge.mk_edge, δ_naturality_apply, fst_pullbackSimplex,
    snd_pullbackSimplex, T.d₂, T.d₀, T.d₁, t.d₂, t.d₀, t.d₁]

end Lift

section Main

variable {C X : SSet.{u}} {q : C ⟶ X} [InnerFibration q]

open SSet.ArrowVertex

/-- A vertex over `x` as one of the fibre. -/
noncomputable def fiberVertex {x : X _⦋0⦌} {c : C _⦋0⦌} (hc : q.app _ c = x) : (fiber q x) _⦋0⦌ :=
  pullbackSimplex c (stdSimplex.obj₀Equiv.symm 0) (hc.trans (const_app_zero _ _).symm)

/-- A Cartesian transport contains a Cartesian lift to every vertex. -/
theorem exists_isCartesianEdge {x y : X _⦋0⦌} {f : SSet.Edge x y} (F : FiberAdjunction q f)
    {c : C _⦋0⦌} (hc : q.app _ c = y) :
    ∃ e : C _⦋1⦌, C.δ 0 e = c ∧ q.app _ e = f.edge ∧ SSet.IsCartesianEdge q e := by
  refine ⟨_, ?_, ?_, F.pullHomotopy_cartesian (fiberVertex hc)⟩
  · exact (δ_zero_component _ _).trans ((congrArg (fun m => m.app _ (fiberVertex hc))
      F.pullHomotopy_one).trans (fst_pullbackSimplex _ _ _))
  · rw [← SSet.yonedaEquiv_comp, Category.assoc, F.pullHomotopy_over, component_snd]

/-- A coCartesian transport contains a coCartesian lift from every vertex. -/
theorem exists_isCocartesianEdge {x y : X _⦋0⦌} {f : SSet.Edge x y} (F : FiberAdjunction q f)
    {c : C _⦋0⦌} (hc : q.app _ c = x) :
    ∃ e : C _⦋1⦌, C.δ 1 e = c ∧ q.app _ e = f.edge ∧ SSet.IsCocartesianEdge q e := by
  refine ⟨_, ?_, ?_, F.pushHomotopy_cocartesian (fiberVertex hc)⟩
  · exact (δ_one_component _ _).trans ((congrArg (fun m => m.app _ (fiberVertex hc))
      F.pushHomotopy_zero).trans (fst_pullbackSimplex _ _ _))
  · rw [← SSet.yonedaEquiv_comp, Category.assoc, F.pushHomotopy_over, component_snd]

omit [InnerFibration q] in
/-- Three 2-simplices with common sides, in terms of their edges. -/
theorem exists_compStructs {T₁ T₂ T₃ : C _⦋2⦌} (h₁₂ : C.δ 1 T₁ = C.δ 1 T₂)
    (h₂₃ : C.δ 2 T₂ = C.δ 1 T₃) :
    ∃ (c'' c d e e' : C _⦋0⦌) (a : SSet.Edge c'' c) (b' : SSet.Edge c d) (a' : SSet.Edge e' d)
      (b : SSet.Edge c'' e) (v : SSet.Edge e e') (w : SSet.Edge c'' e') (k : SSet.Edge c'' d)
      (S₁ : SSet.Edge.CompStruct a b' k) (S₂ : SSet.Edge.CompStruct w a' k)
      (S₃ : SSet.Edge.CompStruct b v w), S₁.simplex = T₁ ∧ S₂.simplex = T₂ ∧ S₃.simplex = T₃ := by
  have e₀ (T : C _⦋2⦌) : C.δ 1 (C.δ 0 T) = C.δ 0 (C.δ 2 T) :=
    (δ_comp_δ_apply (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide) T).symm
  have e₁ (T : C _⦋2⦌) : C.δ 0 (C.δ 1 T) = C.δ 0 (C.δ 0 T) :=
    δ_comp_δ_apply (i := (0 : Fin 2)) (j := (0 : Fin 2)) le_rfl T
  have e₂ (T : C _⦋2⦌) : C.δ 1 (C.δ 2 T) = C.δ 1 (C.δ 1 T) :=
    δ_comp_δ_apply (i := (1 : Fin 2)) (j := (1 : Fin 2)) le_rfl T
  have hs : C.δ 1 (C.δ 2 T₂) = C.δ 1 (C.δ 2 T₁) := by rw [e₂, ← h₁₂, e₂]
  exact ⟨_, _, _, _, _, _, _, _, _, SSet.Edge.mk (C.δ 0 T₃) (e₀ T₃) (by rw [← e₁, ← h₂₃, e₀]), _, _,
    SSet.Edge.CompStruct.mk (e₀₁ := SSet.Edge.mk (C.δ 2 T₁) rfl rfl)
      (e₁₂ := SSet.Edge.mk (C.δ 0 T₁) (e₀ T₁) rfl)
      (e₀₂ := SSet.Edge.mk (C.δ 1 T₁) (e₂ T₁).symm (e₁ T₁)) T₁ rfl rfl rfl,
    SSet.Edge.CompStruct.mk (e₀₁ := SSet.Edge.mk (C.δ 2 T₂) hs (e₀ T₂).symm)
      (e₁₂ := SSet.Edge.mk (C.δ 0 T₂) rfl (by rw [← e₁, ← h₁₂, e₁])) T₂ rfl rfl h₁₂.symm,
    SSet.Edge.CompStruct.mk
      (e₀₁ := SSet.Edge.mk (C.δ 2 T₃) (by rw [e₂, ← h₂₃, hs]) rfl) T₃ rfl rfl h₂₃.symm,
    rfl, rfl, rfl⟩

variable {x'' x y'' y : X _⦋0⦌} {f'' : SSet.Edge x'' y''} {g : SSet.Edge y'' y}
  {g'' : SSet.Edge x'' x} {f : SSet.Edge x y} {h : SSet.Edge x'' y}
  {τ₁ : SSet.Edge.CompStruct f'' g h} {τ₂ : SSet.Edge.CompStruct g'' f h}
  {F'' : FiberAdjunction q f''} {G : FiberAdjunction q g} {G'' : FiberAdjunction q g''}
  {F : FiberAdjunction q f} {H : FiberAdjunction q h} {φ₁ : H.pull ≅ G.pull ≫ F''.pull}
  {φ₂ : H.pull ≅ F.pull ≫ G''.pull}

/-- If the Beck–Chevalley transformation of a square is invertible, then the fibration has the
Beck–Chevalley property for the square. -/
theorem nonempty_invStruct_of_isIso (hφ₁ : IsPullbackComparison τ₁ F'' G H φ₁.hom)
    (hφ₂ : IsPullbackComparison τ₂ G'' F H φ₂.hom)
    (hiso : IsIso ((Bicategory.mateEquiv F.adj F''.adj).symm (φ₂.inv ≫ φ₁.hom)))
    {c'' c d e e' : C _⦋0⦌} {a : SSet.Edge c'' c} {b' : SSet.Edge c d} {a' : SSet.Edge e' d}
    {b : SSet.Edge c'' e} {v : SSet.Edge e e'} {w : SSet.Edge c'' e'} {k : SSet.Edge c'' d}
    (T₁ : SSet.Edge.CompStruct a b' k) (T₂ : SSet.Edge.CompStruct w a' k)
    (T₃ : SSet.Edge.CompStruct b v w) (ha : SSet.IsCartesianEdge q a.edge)
    (hb' : SSet.IsCocartesianEdge q b'.edge) (ha' : SSet.IsCartesianEdge q a'.edge)
    (hb : SSet.IsCocartesianEdge q b.edge) (hT₁ : q.app _ T₁.simplex = τ₂.simplex)
    (hT₂ : q.app _ T₂.simplex = τ₁.simplex) (hT₃ : q.app _ T₃.simplex = X.σ 1 f''.edge) :
    Nonempty (SSet.Edge.InvStruct v) := by
  obtain ⟨V, k', w', hV, h₁, h₂, h₃⟩ := exists_beckChevalley_composites hφ₁ hφ₂
  obtain ⟨V₀, V₁, hV'⟩ := (isHomotopyClass_iff _ _).1 hV
  rw [← hV'] at hiso
  have hVc : InfinityCat.IsInvertibleTransformation V :=
    @isInvertibleTransformation_of_isIso_twoCell _ _ (G''.pull ≫ F''.push) (F.push ≫ G.pull)
      V V₀ V₁ hiso
  obtain ⟨⟨qa, qb', qk⟩, qc'', qc, qd⟩ := app_edges_of_compStruct T₁ hT₁
  obtain ⟨⟨qw, qa', -⟩, -, qe', -⟩ := app_edges_of_compStruct T₂ hT₂
  obtain ⟨⟨qb, qv, -⟩, -, qe, -⟩ := app_edges_of_compStruct (τ := .compId f'') T₃ hT₃
  -- the canonical diagram at `c`
  obtain ⟨T₀₁, hT₀₁, a₁, b₁, c₁⟩ := h₁.exists_simplex (fiberVertex qc)
  obtain ⟨T₀₂, hT₀₂, a₂, b₂, c₂⟩ := h₂.exists_simplex (fiberVertex qc)
  obtain ⟨T₀₃, hT₀₃, a₃, b₃, c₃⟩ := h₃.exists_simplex (fiberVertex qc)
  obtain ⟨c₀'', c₀, d₀, e₀, e₀', a₀, b₀', a₀', b₀, v₀, w₀, k₀, T₀₁, T₀₂, T₀₃, rfl, rfl, rfl⟩ :=
    exists_compStructs (c₁.trans c₂.symm) (a₂.trans c₃.symm)
  rw [T₀₁.d₂] at a₁
  rw [T₀₁.d₀] at b₁
  rw [T₀₂.d₀, component_whiskerRight] at b₂
  rw [T₀₃.d₂, component_whiskerRight] at a₃
  rw [T₀₃.d₀] at b₃
  obtain rfl : c = c₀ := by
    rw [← a₀.tgt_eq, a₁]
    exact ((δ_zero_component _ _).trans ((congrArg (fun m => m.app _ (fiberVertex qc))
      G''.pullHomotopy_one).trans (fst_pullbackSimplex _ _ _))).symm
  obtain ⟨⟨qa₀, qb₀', qk₀⟩, qc₀'', -, qd₀⟩ := app_edges_of_compStruct T₀₁ hT₀₁
  obtain ⟨⟨qw₀, qa₀', -⟩, -, qe₀', -⟩ := app_edges_of_compStruct T₀₂ hT₀₂
  obtain ⟨⟨qb₀, qv₀, -⟩, -, qe₀, -⟩ := app_edges_of_compStruct (τ := .compId f'') T₀₃ hT₀₃
  -- all of it over the square
  have := ChainColimit.quasicategory_stdSimplex.{u} 1
  have := InfinityCat.quasicategory_tensorObj.{u} Δ[1] Δ[1]
  obtain ⟨s, hs₁, hs₂⟩ := InfinityCat.exists_square_map τ₁ τ₂
  have := quasicategory_pullback q s
  obtain ⟨⟨sf'', sg, sh⟩, sx'', sy'', sy⟩ :=
    app_edges_of_compStruct (SSet.unitSquareTriangle 0 1) hs₁
  obtain ⟨⟨sg'', sf, -⟩, -, sx, -⟩ := app_edges_of_compStruct (SSet.unitSquareTriangle 1 0) hs₂
  have sid : s.app _ (SSet.Edge.id (unitSquareVertex 0 1)).edge = (SSet.Edge.id y'').edge :=
    (σ_naturality_apply s 0 _).trans (congrArg (X.σ 0) sy'')
  have s₃ : s.app _ (SSet.Edge.CompStruct.compId (unitSquareEdge 0 0 0 1)).simplex =
      X.σ 1 f''.edge := (σ_naturality_apply s 1 _).trans (congrArg (X.σ 1) sf'')
  obtain ⟨L₁⟩ := nonempty_compStruct_liftEdge T₁ (unitSquareTriangle 1 0) (hT₁.trans hs₂.symm)
    (qc''.trans sx''.symm) (qc.trans sx.symm) (qd.trans sy.symm) (qa.trans sg''.symm)
    (qb'.trans sf.symm) (qk.trans sh.symm)
  obtain ⟨L₂⟩ := nonempty_compStruct_liftEdge T₂ (unitSquareTriangle 0 1) (hT₂.trans hs₁.symm)
    (qc''.trans sx''.symm) (qe'.trans sy''.symm) (qd.trans sy.symm) (qw.trans sf''.symm)
    (qa'.trans sg.symm) (qk.trans sh.symm)
  obtain ⟨L₃⟩ := nonempty_compStruct_liftEdge T₃ (.compId (unitSquareEdge 0 0 0 1))
    (hT₃.trans s₃.symm) (qc''.trans sx''.symm) (qe.trans sy''.symm) (qe'.trans sy''.symm)
    (qb.trans sf''.symm) (qv.trans sid.symm) (qw.trans sf''.symm)
  obtain ⟨L₀₁⟩ := nonempty_compStruct_liftEdge T₀₁ (unitSquareTriangle 1 0) (hT₀₁.trans hs₂.symm)
    (qc₀''.trans sx''.symm) (qc.trans sx.symm) (qd₀.trans sy.symm) (qa₀.trans sg''.symm)
    (qb₀'.trans sf.symm) (qk₀.trans sh.symm)
  obtain ⟨L₀₂⟩ := nonempty_compStruct_liftEdge T₀₂ (unitSquareTriangle 0 1) (hT₀₂.trans hs₁.symm)
    (qc₀''.trans sx''.symm) (qe₀'.trans sy''.symm) (qd₀.trans sy.symm) (qw₀.trans sf''.symm)
    (qa₀'.trans sg.symm) (qk₀.trans sh.symm)
  obtain ⟨L₀₃⟩ := nonempty_compStruct_liftEdge T₀₃ (.compId (unitSquareEdge 0 0 0 1))
    (hT₀₃.trans s₃.symm) (qc₀''.trans sx''.symm) (qe₀.trans sy''.symm) (qe₀'.trans sy''.symm)
    (qb₀.trans sf''.symm) (qv₀.trans sid.symm) (qw₀.trans sf''.symm)
  have hv₀ : InfinityCat.IsInvertibleEdge v₀ := by
    refine isInvertibleEdge_of_edge_eq ?_
      ((hVc (fiberVertex qc)).map (pullback.fst q (SSet.const y'')))
    rw [b₃, ← Category.assoc, SSet.yonedaEquiv_comp]
    rfl
  have hthin := isThin_tensorObj (isThin_stdSimplex.{u} 1) (isThin_stdSimplex.{u} 1)
  have hv := isInvertibleEdge_of_isThin (p := pullback.snd q s) hthin
    ⟨MorphismProperty.pullback_snd (P := innerFibrations) _ _ (mem_innerFibrations q)⟩
    L₁ L₂ L₃ L₀₁ L₀₂ L₀₃
    (isCartesianEdge_pullback_snd s (by rwa [fst_liftEdge]))
    (isCartesianEdge_pullback_snd s (by rw [fst_liftEdge, a₁]; exact G''.pullHomotopy_cartesian _))
    (isCartesianEdge_pullback_snd s (by rwa [fst_liftEdge]))
    (isCartesianEdge_pullback_snd s (by rw [fst_liftEdge, b₂]; exact G.pullHomotopy_cartesian _))
    (isCocartesianEdge_pullback_snd s (by rwa [fst_liftEdge]))
    (isCocartesianEdge_pullback_snd s
      (by rw [fst_liftEdge, a₃]; exact F''.pushHomotopy_cocartesian _))
    (isCocartesianEdge_pullback_snd s (by rwa [fst_liftEdge]))
    (isCocartesianEdge_pullback_snd s
      (by rw [fst_liftEdge, b₁]; exact F.pushHomotopy_cocartesian _))
    (by rw [snd_pullbackSimplex, snd_pullbackSimplex])
    (by rw [snd_pullbackSimplex, snd_pullbackSimplex])
    (by rw [snd_pullbackSimplex, snd_pullbackSimplex])
    (by rw [snd_pullbackSimplex, snd_pullbackSimplex])
    (by rw [snd_pullbackSimplex, snd_pullbackSimplex])
    (InfinityCat.isInvertibleEdge_of_isPullback (IsPullback.of_hasPullback q s) _
      (isInvertibleEdge_of_edge_eq (fst_liftEdge v₀ _ (qv₀.trans sid.symm) (qe₀.trans sy''.symm)
        (qe₀'.trans sy''.symm)).symm hv₀)
      (snd_pullbackSimplex _ _ (qv₀.trans sid.symm)))
  obtain ⟨I⟩ := hv.nonempty_invStruct
  exact ⟨(I.map (pullback.fst q s)).ofEq (fst_liftEdge _ _ _ _ _)⟩

/-- An inner fibration with functors `f_! ⊣ f^*` for every edge `f` is a Beck–Chevalley fibration if
the Beck–Chevalley transformations of the pullback squares are invertible. -/
theorem isBeckChevalleyFibration_of_isIso
    (adj : ∀ ⦃x y : X _⦋0⦌⦄ (f : SSet.Edge x y), FiberAdjunction q f)
    (comp : ∀ ⦃x y z : X _⦋0⦌⦄ ⦃f : SSet.Edge x y⦄ ⦃g : SSet.Edge y z⦄ ⦃h : SSet.Edge x z⦄,
      SSet.Edge.CompStruct f g h → ((adj h).pull ≅ (adj g).pull ≫ (adj f).pull))
    (hcomp : ∀ ⦃x y z : X _⦋0⦌⦄ ⦃f : SSet.Edge x y⦄ ⦃g : SSet.Edge y z⦄ ⦃h : SSet.Edge x z⦄
      (τ : SSet.Edge.CompStruct f g h), IsPullbackComparison τ (adj f) (adj g) (adj h) (comp τ).hom)
    (hiso : ∀ ⦃x'' x y'' y : X _⦋0⦌⦄ ⦃f'' : SSet.Edge x'' y''⦄ ⦃g : SSet.Edge y'' y⦄
      ⦃g'' : SSet.Edge x'' x⦄ ⦃f : SSet.Edge x y⦄ ⦃h : SSet.Edge x'' y⦄
      (τ₁ : SSet.Edge.CompStruct f'' g h) (τ₂ : SSet.Edge.CompStruct g'' f h),
      IsPullbackSquare τ₁ τ₂ → IsIso ((Bicategory.mateEquiv (adj f).adj (adj f'').adj).symm
        ((comp τ₂).inv ≫ (comp τ₁).hom))) : IsBeckChevalleyFibration q :=
  ⟨inferInstance, fun _ s h => exists_isCartesianEdge (adj (SSet.Edge.mk' s)) h.symm,
    fun _ s h => exists_isCocartesianEdge (adj (SSet.Edge.mk' s)) h.symm,
    fun _ _ _ _ _ _ _ _ _ τ₁ τ₂ hτ _ _ _ _ _ _ _ _ _ _ _ _ T₁ T₂ T₃ =>
      nonempty_invStruct_of_isIso (hcomp τ₁) (hcomp τ₂) (hiso τ₁ τ₂ hτ) T₁ T₂ T₃⟩

end Main

end ComplementaryLemmas
