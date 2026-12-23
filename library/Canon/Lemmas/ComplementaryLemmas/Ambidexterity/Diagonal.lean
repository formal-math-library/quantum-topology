import Canon.Lemmas.FoundationalLemmas.Spectrification.FinalSquare
import Canon.Lemmas.InfinityCat.CatTransfer.EdgeEnds
import Canon.Lemmas.InfinityCat.CylinderExtension
import Canon.Lemmas.InfinityCat.PointwiseInvertible
import Canon.Lemmas.InfinityCat.RelativeAdjoint.FinalUnique
import Canon.Lemmas.InfinityCat.RelativeAdjoint.RightPreservesCartesian
import Canon.Lemmas.InfinityCat.RestrictionOfScalars.Opposite

/-!
# The diagonal of a kernel pair

Let a square of a quasicategory be a pullback square.  Every other square with the same two edges
into the last corner maps to it, by an edge between the first corners and two 3-simplices, one for
each triangle of the squares.  The side opposite to an equivalence is an equivalence.

For a kernel pair, the pullback of an edge `f : x ⟶ y` along itself, the square with two identity
edges of `x` gives the diagonal, and the diagonal of an equivalence is an equivalence.

## Main results

* `ComplementaryLemmas.exists_arrow_to_pullback`: the map to a pullback square.
* `ComplementaryLemmas.nonempty_invStruct_of_isPullbackSquare`: pullbacks of equivalences.
* `ComplementaryLemmas.exists_diagonal`, `ComplementaryLemmas.nonempty_invStruct_diagonal`: the diagonal.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open FoundationalLemmas.Spectrification

namespace ComplementaryLemmas

variable {X : SSet.{u}}

/-- The contraction of the square onto its side `Δ[1] × {1}`. -/
noncomputable def squareToSide : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
  lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ mapOfPair maxHom)

/-- The ends of the edge of maps that a homotopy names. -/
theorem δ_yonedaEquiv_curry {K : SSet.{u}} (H : K ⊗ Δ[1] ⟶ X) :
    ((ihom K).obj X).δ 1 (SSet.yonedaEquiv (MonoidalClosed.curry H)) =
        homVertexEquiv K X (ι₀ ≫ H) ∧
      ((ihom K).obj X).δ 0 (SSet.yonedaEquiv (MonoidalClosed.curry H)) =
        homVertexEquiv K X (ι₁ ≫ H) := by
  have h := CatTransfer.homVertexEquiv_symm_ends
    (Edge.mk' (SSet.yonedaEquiv (MonoidalClosed.curry H)))
  simp only [Edge.mk'_edge, Equiv.symm_apply_apply, MonoidalClosed.uncurry_curry] at h
  exact ⟨(Equiv.symm_apply_eq _).1 h.1.symm, (Equiv.symm_apply_eq _).1 h.2.symm⟩

variable [Quasicategory X]

/-- An edge between vertices that are final over a map is invertible when its image is. -/
theorem isInvertibleEdge_of_isFinalOver {Z S : SSet.{u}} [Quasicategory Z] [Quasicategory S]
    {π : Z ⟶ S} {x y : Z _⦋0⦌} (hx : IsFinalOver π x) (hy : IsFinalOver π y) (e : Edge x y)
    (he : IsInvertibleEdge (e.map π)) : IsInvertibleEdge e := by
  have : Quasicategory Z.op := SSet.JoyalHorn.quasicategory_op
  have : Quasicategory S.op := SSet.JoyalHorn.quasicategory_op
  rw [← isInvertibleEdge_opEdge_iff] at he ⊢
  obtain ⟨I⟩ := he.nonempty_invStruct
  exact (isInvertibleEdge_iff_edge _).2
    (hy.isInitialOver_op.isInvertibleEdge hx.isInitialOver_op (opEdge e) (I.ofEq rfl))

/-- In a pullback square the first side in the second direction is invertible when the last one
is: the square maps to the square that is constant in this direction, and both are final over their
cospans. -/
theorem isInvertibleEdge_left_of_isPullbackSquare (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X)
    (hz : IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z))
    (h : X.IsInvertibleEdge (z.app _ (unitSquareEdge 1 0 1 1).edge)) :
    X.IsInvertibleEdge (z.app _ (unitSquareEdge 0 0 0 1).edge) := by
  let S : SSet.{u} := (Δ[1] : SSet.{u}) ⊗ Δ[1]
  let π := (MonoidalClosed.pre squareCospan.{u}.ι).app X
  let H : S ⊗ Δ[1] ⟶ X := squareToSide ≫ z
  let b : (Δ[1] : SSet.{u}) ⟶ X := lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ z
  have h₀ : ι₀ ≫ H = z := by
    rw [← Category.id_comp z, ← Category.assoc]
    refine congrArg (· ≫ z) ?_
    ext d ⟨p, q⟩ <;> refine SSet.stdSimplex.ext _ _ fun l => ?_
    · rfl
    · exact max_eq_left (Fin.zero_le _)
  have h₁ : ι₁ ≫ H = fst _ _ ≫ b := by
    rw [← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ z) ?_
    ext d ⟨p, q⟩ <;> refine SSet.stdSimplex.ext _ _ fun l => ?_
    · rfl
    · exact max_eq_right (Fin.le_last _)
  let E : Edge (homVertexEquiv S X z) (homVertexEquiv S X (fst _ _ ≫ b)) :=
    Edge.mk (SSet.yonedaEquiv (MonoidalClosed.curry H))
      ((δ_yonedaEquiv_curry H).1.trans (congrArg _ h₀))
      ((δ_yonedaEquiv_curry H).2.trans (congrArg _ h₁))
  have hE : IsInvertibleEdge E := by
    refine isInvertibleEdge_of_isFinalOver (isFinalOver_pre_squareCospan z hz)
      (isFinalOver_pre_squareCospan _ (isPullbackSquare_fst b)) E ?_
    refine (isInvertibleEdge_iff_edge _).2 ?_
    have key := isInvertibleEdge_curry_of_components (squareCospan.{u}.ι ▷ Δ[1] ≫ H) fun k => by
      obtain ⟨⟨p, q⟩, hk⟩ := k
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective p
      obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective q
      by_cases hj : j = 0
      · obtain rfl := hj
        obtain rfl : i = 1 := hk.elim (fun h => h 0) fun h =>
          absurd (show (0 : Fin 2) = 1 from h 0) (by decide)
        refine cast (congrArg X.IsInvertibleEdge ?_) h
        refine congrArg (z.app _) (Prod.ext ?_ ?_) <;>
          refine SSet.stdSimplex.ext _ _ fun l => ?_ <;> fin_cases l <;> rfl
      · obtain rfl := Fin.eq_one_of_ne_zero j hj
        refine cast (congrArg X.IsInvertibleEdge ?_)
          ((isInvertibleEdge_iff_edge _).1 (isInvertibleEdge_id (z.app _ (unitSquareVertex i 1))))
        refine (σ_naturality_apply z 0 _).symm.trans (congrArg (z.app _) (Prod.ext ?_ ?_)) <;>
          refine SSet.stdSimplex.ext _ _ fun l => ?_
        · rfl
        · exact (max_eq_left (Fin.le_last _)).symm
    rw [← MonoidalClosed.curry_pre_app] at key
    exact key
  obtain ⟨I⟩ := hE.nonempty_invStruct
  refine ⟨(I.map (evalAt X (unitSquareVertex 0 0))).ofEq ?_⟩
  have key : (evalAt X (unitSquareVertex 0 0)).app _ E.edge =
      SSet.yonedaEquiv (lift (const (unitSquareVertex 0 0)) (𝟙 Δ[1]) ≫ H) := by
    refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
    conv_rhs => rw [← MonoidalClosed.uncurry_curry H, MonoidalClosed.uncurry_eq,
      lift_whiskerLeft_assoc, Category.id_comp]
    rw [evalAt, comp_lift_assoc, comp_const, Category.comp_id]
  refine key.trans (congrArg (z.app _) (Prod.ext ?_ ?_)) <;>
    refine SSet.stdSimplex.ext _ _ fun l => ?_ <;> fin_cases l <;> rfl

/-- The simplices of the cylinder on the square that lie at the end `1` or avoid its first
corner. -/
def slimPart : (((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u}).Subcomplex where
  obj _ := {x | (∀ l, stdSimplex.asOrderHom x.2 l = 1) ∨ ∀ l, ¬ (stdSimplex.asOrderHom x.1.1 l = 0 ∧
    stdSimplex.asOrderHom x.1.2 l = 0 ∧ stdSimplex.asOrderHom x.2 l = 1)}
  map φ _ hx := hx.imp (fun h l => h (φ.unop.toOrderHom l)) fun h l => h (φ.unop.toOrderHom l)

/-- The minimum of two points of the interval. -/
def minTime : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[1] :=
  mapOfPair ⟨fun p => min p.1 p.2, fun _ _ h => min_le_min h.1 h.2⟩

open Classical in
/-- A cylinder on the square that is constant on the cospan is drawn back to the start, on the
simplices that do not meet the first corner at the end. -/
theorem exists_slimHomotopy {X : SSet.{u}} (G : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ X)
    (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X)
    (h : squareCospan.ι ▷ Δ[1] ≫ G = fst _ _ ≫ squareCospan.ι ≫ z) :
    ∃ Γ : (slimPart : SSet.{u}) ⊗ Δ[1] ⟶ X,
      (∀ d (x : (slimPart : SSet.{u}).obj d) (s : (Δ[1] : SSet.{u}).obj d),
        (∀ l, stdSimplex.asOrderHom x.1.2 l = 1) → Γ.app d (x, s) = z.app d x.1.1) ∧
      ∀ d (x : (slimPart : SSet.{u}).obj d) (s : (Δ[1] : SSet.{u}).obj d),
        (∀ l, ¬ (stdSimplex.asOrderHom x.1.1.1 l = 0 ∧
          stdSimplex.asOrderHom x.1.1.2 l = 0 ∧ stdSimplex.asOrderHom x.1.2 l = 1)) →
        Γ.app d (x, s) = G.app d (x.1.1, minTime.app d (x.1.2, s)) := by
  have hc : ∀ d (x : ((Δ[1] : SSet.{u}) ⊗ Δ[1]).obj d) (r s : (Δ[1] : SSet.{u}).obj d),
      (∀ l, stdSimplex.asOrderHom r l = 1) → (∀ l, ¬ (stdSimplex.asOrderHom x.1 l = 0 ∧
          stdSimplex.asOrderHom x.2 l = 0 ∧ stdSimplex.asOrderHom r l = 1)) →
      G.app d (x, minTime.app d (r, s)) = z.app d x := by
    intro d x r s hr hx
    have hmem : x ∈ squareCospan.obj d := by
      have key : ∀ {a : (Δ[1] : SSet.{u}).obj d}, stdSimplex.asOrderHom a 0 ≠ 0 →
          ∀ l, stdSimplex.asOrderHom a l = 1 := fun {a} ha l =>
        le_antisymm (Fin.le_last _) ((Fin.eq_one_of_ne_zero _ ha).ge.trans
          ((stdSimplex.asOrderHom a).monotone (Fin.zero_le l)))
      by_cases h₁ : stdSimplex.asOrderHom x.1 0 = 0
      · exact Or.inr (key fun h₂ => hx 0 ⟨h₁, h₂, hr 0⟩)
      · exact Or.inl (key h₁)
    exact congrArg (fun φ => φ.app d (⟨x, hmem⟩, minTime.app d (r, s))) h
  refine ⟨{
    app := fun d => ↾fun y => if ∀ l, stdSimplex.asOrderHom y.1.1.2 l = 1 then z.app d y.1.1.1 else
      G.app d (y.1.1.1, minTime.app d (y.1.1.2, y.2))
    naturality := fun d d' φ => ConcreteCategory.hom_ext _ _ fun y => ?_ }, ?_, ?_⟩
  · let y' : ((slimPart : SSet.{u}) ⊗ Δ[1]).obj d' := ((slimPart : SSet.{u}) ⊗ Δ[1]).map φ y
    let w : (((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1]).obj d := (y.1.1.1, minTime.app d (y.1.1.2, y.2))
    have hG : G.app d' (y'.1.1.1, minTime.app d' (y'.1.1.2, y'.2)) = X.map φ (G.app d w) :=
      NatTrans.naturality_apply G φ w
    change (if ∀ l, stdSimplex.asOrderHom y'.1.1.2 l = 1 then z.app d' y'.1.1.1 else
      G.app d' (y'.1.1.1, minTime.app d' (y'.1.1.2, y'.2))) =
        X.map φ (if ∀ l, stdSimplex.asOrderHom y.1.1.2 l = 1 then z.app d y.1.1.1 else G.app d w)
    by_cases hy : ∀ l, stdSimplex.asOrderHom y.1.1.2 l = 1
    · exact (if_pos fun l => hy (φ.unop.toOrderHom l)).trans
        ((NatTrans.naturality_apply z φ y.1.1.1).trans (congrArg (X.map φ) (if_pos hy).symm))
    · refine Eq.trans ?_ (hG.trans (congrArg (X.map φ) (if_neg hy).symm))
      by_cases hy' : ∀ l, stdSimplex.asOrderHom y'.1.1.2 l = 1
      · exact (if_pos hy').trans (hc d' y'.1.1.1 y'.1.1.2 y'.2 hy' fun l =>
          (y.1.2.resolve_left hy) (φ.unop.toOrderHom l)).symm
      · exact if_neg hy'
  · intro d x s hx
    exact if_pos hx
  · intro d x s hx
    by_cases hx' : ∀ l, stdSimplex.asOrderHom x.1.2 l = 1
    · exact (if_pos hx').trans (hc d x.1.1 x.1.2 s hx' hx).symm
    · exact if_neg hx'

/-- A square with the same cospan as a pullback square maps to it by a cylinder that moves only the
first corner. -/
theorem exists_slimCylinder (z₀ z₁ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X)
    (h : squareCospan.ι ≫ z₀ = squareCospan.ι ≫ z₁)
    (hz : IsPullbackSquare ((unitSquareTriangle 0 1).map z₁) ((unitSquareTriangle 1 0).map z₁)) :
    ∃ F : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ X,
      (∀ d (x : (((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1]).obj d),
        (∀ l, stdSimplex.asOrderHom x.2 l = 1) → F.app d x = z₁.app d x.1) ∧
      ∀ d (x : (((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1]).obj d),
        (∀ l, ¬ (stdSimplex.asOrderHom x.1.1 l = 0 ∧ stdSimplex.asOrderHom x.1.2 l = 0 ∧
          stdSimplex.asOrderHom x.2 l = 1)) → F.app d x = z₀.app d x.1 := by
  let π := (MonoidalClosed.pre squareCospan.{u}.ι).app X
  obtain ⟨e, he⟩ := (isFinalOver_pre_squareCospan z₁ hz).exists_edge_over
    (y := homVertexEquiv _ X z₀) ((pre_app_homVertexEquiv _ z₀).trans
      ((congrArg _ h).trans (pre_app_homVertexEquiv _ z₁).symm))
  let G : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ X :=
    MonoidalClosed.uncurry (SSet.yonedaEquiv.symm e.edge)
  have hG₀ : ι₀ ≫ G = z₀ :=
    (CatTransfer.homVertexEquiv_symm_ends e).1.trans (Equiv.symm_apply_apply _ _)
  have hG₁ : ι₁ ≫ G = z₁ :=
    (CatTransfer.homVertexEquiv_symm_ends e).2.trans (Equiv.symm_apply_apply _ _)
  have hG : squareCospan.ι ▷ Δ[1] ≫ G = fst _ _ ≫ squareCospan.ι ≫ z₁ := by
    have hconst : SSet.yonedaEquiv.symm e.edge ≫ π =
        const (homVertexEquiv _ X (squareCospan.ι ≫ z₁)) := by
      rw [yonedaEquiv_symm_comp, he, pre_app_homVertexEquiv, Equiv.symm_apply_eq]
      rfl
    have hw := homVertexEquiv_symm_eq_lift_ev (homVertexEquiv _ X (squareCospan.ι ≫ z₁))
    rw [Equiv.symm_apply_apply] at hw
    rw [← uncurry_comp_pre, hconst, MonoidalClosed.uncurry_eq]
    conv_rhs => rw [hw, ← Category.assoc]
    refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · rw [whiskerLeft_fst, Category.assoc, lift_fst, Category.comp_id]
    · rw [whiskerLeft_snd, Category.assoc, lift_snd, comp_const, comp_const]
  obtain ⟨Γ, hΓ₁, hΓ⟩ := exists_slimHomotopy G z₁ hG
  have hmem : ∀ x : (((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1]) _⦋0⦌, x ∈ slimPart.obj (op ⦋0⦌) := by
    intro x
    by_cases hx : stdSimplex.asOrderHom x.2 0 = 1
    · exact Or.inl fun l => (congrArg _ (Subsingleton.elim (α := Fin 1) l 0)).trans hx
    · exact Or.inr fun l hl => hx ((congrArg _ (Subsingleton.elim (α := Fin 1) 0 l)).trans hl.2.2)
  have hone : ∀ d (r : (Δ[1] : SSet.{u}).obj d), (∀ l, stdSimplex.asOrderHom r l = 1) →
      r = (const (stdSimplex.obj₀Equiv.symm 1) : (Δ[1] : SSet.{u}) ⟶ Δ[1]).app d r :=
    fun d r hr => SSet.stdSimplex.ext _ _ hr
  obtain ⟨H, hH, hH₁⟩ := exists_cylinder_extension slimPart hmem Γ G (by
      ext d x
      change Γ.app d (x, _) = G.app d x.1
      rcases x.2 with hx | hx
      · refine (hΓ₁ d x _ hx).trans ?_
        rw [← hG₁]
        exact congrArg (G.app d) (Prod.ext rfl (hone d _ hx).symm)
      · refine (hΓ d x _ hx).trans (congrArg (G.app d) (Prod.ext rfl ?_))
        exact SSet.stdSimplex.ext _ _ fun l => min_eq_left (Fin.le_last _)) fun n b _ hbA => by
      have hlast : stdSimplex.asOrderHom b.2 (Fin.last _) = 1 := by
        by_contra hne
        refine hbA (Or.inr fun l hl => hne ?_)
        exact le_antisymm (Fin.le_last _)
          (hl.2.2.ge.trans ((stdSimplex.asOrderHom b.2).monotone (Fin.le_last l)))
      let v : (slimPart : SSet.{u}) _⦋0⦌ := ⟨(((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1]).map
        (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))).op b, hmem _⟩
      refine ⟨(Edge.InvStruct.invStructId (z₁.app _ v.1.1)).ofEq ?_⟩
      refine Eq.trans ?_ (hΓ₁ (op ⦋1⦌) ((const v : Δ[1] ⟶ _).app _ (SSet.yonedaEquiv (𝟙 Δ[1])))
        (SSet.yonedaEquiv (𝟙 Δ[1])) fun _ => hlast).symm
      refine (σ_naturality_apply z₁ 0 _).symm.trans (congrArg (z₁.app _) ?_)
      exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => ((Δ[1] : SSet.{u}) ⊗ Δ[1]).map φ.op v.1.1)
        (Subsingleton.elim _ _)
  have hval : ∀ d (x : (slimPart : SSet.{u}).obj d), (ι₀ ≫ H).app d x.1 =
      Γ.app d (x, stdSimplex.objMk ⟨fun _ => 0, fun _ _ _ => le_rfl⟩) := fun d x =>
    congrArg (fun φ : (slimPart : SSet.{u}) ⊗ Δ[1] ⟶ X =>
      φ.app d (x, stdSimplex.objMk ⟨fun _ => 0, fun _ _ _ => le_rfl⟩)) hH
  refine ⟨ι₀ ≫ H, fun d x hx => (hval d ⟨x, Or.inl hx⟩).trans (hΓ₁ d _ _ hx),
    fun d x hx => (hval d ⟨x, Or.inr hx⟩).trans ((hΓ d _ _ hx).trans ?_)⟩
  rw [← hG₀]
  refine congrArg (G.app d) (Prod.ext rfl ?_)
  exact SSet.stdSimplex.ext _ _ fun l => min_eq_right (Fin.zero_le _)

omit [Quasicategory X] in
/-- Two squares with the same sides into the last corner have the same cospan. -/
theorem squareCospan_ι_comp_eq {z₀ z₁ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X}
    (h₁ : z₀.app _ (unitSquareEdge 1 0 1 1).edge = z₁.app _ (unitSquareEdge 1 0 1 1).edge)
    (h₂ : z₀.app _ (unitSquareEdge 0 1 1 1).edge = z₁.app _ (unitSquareEdge 0 1 1 1).edge) :
    squareCospan.ι ≫ z₀ = squareCospan.ι ≫ z₁ := by
  have e₁ : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u})) ≫ z₀ =
      lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ z₁ := by
    apply SSet.yonedaEquiv.injective
    refine Eq.trans (congrArg (z₀.app _) ?_) (h₁.trans (congrArg (z₁.app _) ?_)) <;>
    · refine Prod.ext ?_ ?_ <;> refine SSet.stdSimplex.ext _ _ fun l => ?_ <;> fin_cases l <;> rfl
  have e₂ : lift (𝟙 (Δ[1] : SSet.{u})) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ z₀ =
      lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ z₁ := by
    apply SSet.yonedaEquiv.injective
    refine Eq.trans (congrArg (z₀.app _) ?_) (h₂.trans (congrArg (z₁.app _) ?_)) <;>
    · refine Prod.ext ?_ ?_ <;> refine SSet.stdSimplex.ext _ _ fun l => ?_ <;> fin_cases l <;> rfl
  ext d ⟨⟨p, q⟩, h | h⟩
  · obtain rfl : p = (const (stdSimplex.obj₀Equiv.symm 1) : (Δ[1] : SSet.{u}) ⟶ Δ[1]).app d q :=
      SSet.stdSimplex.ext _ _ h
    exact congrArg (fun φ => φ.app d q) e₁
  · obtain rfl : q = (const (stdSimplex.obj₀Equiv.symm 1) : (Δ[1] : SSet.{u}) ⟶ Δ[1]).app d p :=
      SSet.stdSimplex.ext _ _ h
    exact congrArg (fun φ => φ.app d p) e₂

/-- **The universal property of a pullback square**, for one arrow: given two triangles with a
common side `c` out of a vertex `w` whose last edges are those of the square, there are an edge from
`w` to the first corner, three triangles on it and two 3-simplices with these faces. -/
theorem exists_arrow_to_pullback {w x'' x y'' y : X _⦋0⦌} {f'' : Edge x'' y''} {g : Edge y'' y}
    {g'' : Edge x'' x} {f : Edge x y} {h : Edge x'' y} {τ₁ : Edge.CompStruct f'' g h}
    {τ₂ : Edge.CompStruct g'' f h} (hp : IsPullbackSquare τ₁ τ₂) {a : Edge w y''} {b : Edge w x}
    {c : Edge w y} (σ₁ : Edge.CompStruct a g c) (σ₂ : Edge.CompStruct b f c) :
    ∃ (v : Edge w x'') (d₁ : Edge.CompStruct v f'' a) (d₂ : Edge.CompStruct v g'' b)
      (k : Edge.CompStruct v h c) (t₁ t₂ : X _⦋3⦌),
      (X.δ 0 t₁ = τ₁.simplex ∧ X.δ 1 t₁ = σ₁.simplex ∧ X.δ 2 t₁ = k.simplex ∧
        X.δ 3 t₁ = d₁.simplex) ∧
      X.δ 0 t₂ = τ₂.simplex ∧ X.δ 1 t₂ = σ₂.simplex ∧ X.δ 2 t₂ = k.simplex ∧
        X.δ 3 t₂ = d₂.simplex := by
  obtain ⟨z₁, h₁, h₁'⟩ := exists_square_map τ₁ τ₂
  obtain ⟨z₀, h₀, h₀'⟩ := exists_square_map σ₁ σ₂
  have hz := (NerveSquare.isPullbackSquare_congr (τ₁ := (unitSquareTriangle 0 1).map z₁)
    (τ₂ := (unitSquareTriangle 1 0).map z₁) h₁ h₁').2 hp
  obtain ⟨F, hF₁, hF₀⟩ := exists_slimCylinder z₀ z₁ (squareCospan_ι_comp_eq
    (((unitSquareTriangle 1 0).map z₀).d₀.symm.trans ((congrArg (X.δ 0) h₀').trans (σ₂.d₀.trans
      (τ₂.d₀.symm.trans ((congrArg (X.δ 0) h₁').symm.trans ((unitSquareTriangle 1 0).map z₁).d₀)))))
    (((unitSquareTriangle 0 1).map z₀).d₀.symm.trans ((congrArg (X.δ 0) h₀).trans (σ₁.d₀.trans
      (τ₁.d₀.symm.trans ((congrArg (X.δ 0) h₁).symm.trans
        ((unitSquareTriangle 0 1).map z₁).d₀)))))) hz
  let W : SSet.{u} := ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1]
  let cell {n : ℕ} (p q r : Fin (n + 1) →o Fin 2) : W _⦋n⦌ :=
    ((stdSimplex.objMk p, stdSimplex.objMk q), stdSimplex.objMk r)
  let V : W _⦋1⦌ := cell ⟨![0, 0], by unfold Monotone; decide⟩ ⟨![0, 0], by unfold Monotone; decide⟩
    ⟨![0, 1], by unfold Monotone; decide⟩
  let K : W _⦋2⦌ := cell ⟨![0, 0, 1], by unfold Monotone; decide⟩
    ⟨![0, 0, 1], by unfold Monotone; decide⟩ ⟨![0, 1, 1], by unfold Monotone; decide⟩
  let D₁ : W _⦋2⦌ := cell ⟨![0, 0, 0], by unfold Monotone; decide⟩
    ⟨![0, 0, 1], by unfold Monotone; decide⟩ ⟨![0, 1, 1], by unfold Monotone; decide⟩
  let D₂ : W _⦋2⦌ := cell ⟨![0, 0, 1], by unfold Monotone; decide⟩
    ⟨![0, 0, 0], by unfold Monotone; decide⟩ ⟨![0, 1, 1], by unfold Monotone; decide⟩
  let T₁ : W _⦋3⦌ := cell ⟨![0, 0, 0, 1], by unfold Monotone; decide⟩
    ⟨![0, 0, 1, 1], by unfold Monotone; decide⟩ ⟨![0, 1, 1, 1], by unfold Monotone; decide⟩
  let T₂ : W _⦋3⦌ := cell ⟨![0, 0, 1, 1], by unfold Monotone; decide⟩
    ⟨![0, 0, 0, 1], by unfold Monotone; decide⟩ ⟨![0, 1, 1, 1], by unfold Monotone; decide⟩
  have e₁ {n : ℕ} (i : Fin (n + 2)) (T : W _⦋n + 1⦌) (s : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋n⦌)
      (hs : ∀ l : Fin (n + 1), stdSimplex.asOrderHom (W.δ i T).1.1 l = stdSimplex.asOrderHom s.1 l ∧
        stdSimplex.asOrderHom (W.δ i T).1.2 l = stdSimplex.asOrderHom s.2 l ∧
        stdSimplex.asOrderHom (W.δ i T).2 l = 1) : X.δ i (F.app _ T) = z₁.app _ s :=
    (δ_naturality_apply F i T).symm.trans ((hF₁ _ _ fun l => (hs l).2.2).trans (congrArg _
      (Prod.ext (SSet.stdSimplex.ext _ _ fun l => (hs l).1)
        (SSet.stdSimplex.ext _ _ fun l => (hs l).2.1))))
  have e₀ {n : ℕ} (i : Fin (n + 2)) (T : W _⦋n + 1⦌) (s : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋n⦌)
      (hs : ∀ l : Fin (n + 1), stdSimplex.asOrderHom (W.δ i T).1.1 l = stdSimplex.asOrderHom s.1 l ∧
        stdSimplex.asOrderHom (W.δ i T).1.2 l = stdSimplex.asOrderHom s.2 l ∧
        ¬ (stdSimplex.asOrderHom (W.δ i T).1.1 l = 0 ∧ stdSimplex.asOrderHom (W.δ i T).1.2 l = 0 ∧
          stdSimplex.asOrderHom (W.δ i T).2 l = 1)) : X.δ i (F.app _ T) = z₀.app _ s :=
    (δ_naturality_apply F i T).symm.trans ((hF₀ _ _ fun l => (hs l).2.2).trans (congrArg _
      (Prod.ext (SSet.stdSimplex.ext _ _ fun l => (hs l).1)
        (SSet.stdSimplex.ext _ _ fun l => (hs l).2.1))))
  have e {n : ℕ} (i : Fin (n + 2)) (T : W _⦋n + 1⦌) (s : W _⦋n⦌)
      (hs : ∀ l : Fin (n + 1), stdSimplex.asOrderHom (W.δ i T).1.1 l =
          stdSimplex.asOrderHom s.1.1 l ∧ stdSimplex.asOrderHom (W.δ i T).1.2 l =
          stdSimplex.asOrderHom s.1.2 l ∧ stdSimplex.asOrderHom (W.δ i T).2 l =
          stdSimplex.asOrderHom s.2 l) : X.δ i (F.app _ T) = F.app _ s :=
    (δ_naturality_apply F i T).symm.trans (congrArg _
      (Prod.ext (Prod.ext (SSet.stdSimplex.ext _ _ fun l => (hs l).1)
        (SSet.stdSimplex.ext _ _ fun l => (hs l).2.1))
          (SSet.stdSimplex.ext _ _ fun l => (hs l).2.2)))
  have hf'' : z₁.app _ (unitSquareEdge 0 0 0 1).edge = f''.edge :=
    ((unitSquareTriangle 0 1).map z₁).d₂.symm.trans ((congrArg (X.δ 2) h₁).trans τ₁.d₂)
  have hg'' : z₁.app _ (unitSquareEdge 0 0 1 0).edge = g''.edge :=
    ((unitSquareTriangle 1 0).map z₁).d₂.symm.trans ((congrArg (X.δ 2) h₁').trans τ₂.d₂)
  have hh : z₁.app _ (unitSquareEdge 0 0 1 1).edge = h.edge :=
    ((unitSquareTriangle 0 1).map z₁).d₁.symm.trans ((congrArg (X.δ 1) h₁).trans τ₁.d₁)
  have ha : z₀.app _ (unitSquareEdge 0 0 0 1).edge = a.edge :=
    ((unitSquareTriangle 0 1).map z₀).d₂.symm.trans ((congrArg (X.δ 2) h₀).trans σ₁.d₂)
  have hb : z₀.app _ (unitSquareEdge 0 0 1 0).edge = b.edge :=
    ((unitSquareTriangle 1 0).map z₀).d₂.symm.trans ((congrArg (X.δ 2) h₀').trans σ₂.d₂)
  have hc : z₀.app _ (unitSquareEdge 0 0 1 1).edge = c.edge :=
    ((unitSquareTriangle 0 1).map z₀).d₁.symm.trans ((congrArg (X.δ 1) h₀).trans σ₁.d₁)
  have hw : X.δ 1 (F.app _ V) = w :=
    (e₀ 1 V (unitSquareVertex 0 0) (by decide)).trans
      (((unitSquareEdge 0 0 0 1).map z₀).src_eq.symm.trans ((congrArg (X.δ 1) ha).trans a.src_eq))
  have hx : X.δ 0 (F.app _ V) = x'' :=
    (e₁ 0 V (unitSquareVertex 0 0) (by decide)).trans
      (((unitSquareEdge 0 0 0 1).map z₁).src_eq.symm.trans
        ((congrArg (X.δ 1) hf'').trans f''.src_eq))
  exact ⟨Edge.mk (F.app _ V) hw hx,
    Edge.CompStruct.mk (F.app _ D₁) (e 2 D₁ V (by decide))
      ((e₁ 0 D₁ (unitSquareEdge 0 0 0 1).edge (by decide)).trans hf'')
      ((e₀ 1 D₁ (unitSquareEdge 0 0 0 1).edge (by decide)).trans ha),
    Edge.CompStruct.mk (F.app _ D₂) (e 2 D₂ V (by decide))
      ((e₁ 0 D₂ (unitSquareEdge 0 0 1 0).edge (by decide)).trans hg'')
      ((e₀ 1 D₂ (unitSquareEdge 0 0 1 0).edge (by decide)).trans hb),
    Edge.CompStruct.mk (F.app _ K) (e 2 K V (by decide))
      ((e₁ 0 K (unitSquareEdge 0 0 1 1).edge (by decide)).trans hh)
      ((e₀ 1 K (unitSquareEdge 0 0 1 1).edge (by decide)).trans hc), F.app _ T₁, F.app _ T₂,
    ⟨(e₁ 0 T₁ (unitSquareTriangle 0 1).simplex (by decide)).trans h₁,
      (e₀ 1 T₁ (unitSquareTriangle 0 1).simplex (by decide)).trans h₀, e 2 T₁ K (by decide),
      e 3 T₁ D₁ (by decide)⟩, (e₁ 0 T₂ (unitSquareTriangle 1 0).simplex (by decide)).trans h₁',
      (e₀ 1 T₂ (unitSquareTriangle 1 0).simplex (by decide)).trans h₀', e 2 T₂ K (by decide),
      e 3 T₂ D₂ (by decide)⟩

/-- **Pullbacks of equivalences are equivalences.** -/
theorem nonempty_invStruct_of_isPullbackSquare {x'' x y'' y : X _⦋0⦌} {f'' : Edge x'' y''}
    {g : Edge y'' y} {g'' : Edge x'' x} {f : Edge x y} {h : Edge x'' y}
    {τ₁ : Edge.CompStruct f'' g h} {τ₂ : Edge.CompStruct g'' f h} (hp : IsPullbackSquare τ₁ τ₂)
    (hf : Nonempty f.InvStruct) : Nonempty f''.InvStruct := by
  obtain ⟨I⟩ := hf
  obtain ⟨z, h₁, h₂⟩ := exists_square_map τ₁ τ₂
  have hz := (NerveSquare.isPullbackSquare_congr (τ₁ := (unitSquareTriangle 0 1).map z)
    (τ₂ := (unitSquareTriangle 1 0).map z) h₁ h₂).2 hp
  have hf : z.app _ (unitSquareEdge 1 0 1 1).edge = f.edge :=
    ((unitSquareTriangle 1 0).map z).d₀.symm.trans ((congrArg (X.δ 0) h₂).trans τ₂.d₀)
  have hf'' : z.app _ (unitSquareEdge 0 0 0 1).edge = f''.edge :=
    ((unitSquareTriangle 0 1).map z).d₂.symm.trans ((congrArg (X.δ 2) h₁).trans τ₁.d₂)
  obtain ⟨J⟩ := isInvertibleEdge_left_of_isPullbackSquare z hz (hf ▸ ⟨I.ofEq rfl⟩)
  exact ⟨J.ofEq hf''⟩

/-- **The diagonal of an equivalence is an equivalence.** -/
theorem nonempty_invStruct_diagonal {x y p : X _⦋0⦌} {f : Edge x y} {π₁ π₂ : Edge p x}
    {h : Edge p y} {τ₁ : Edge.CompStruct π₁ f h} {τ₂ : Edge.CompStruct π₂ f h}
    (hp : IsPullbackSquare τ₁ τ₂) {δ : Edge x p} (d : Edge.CompStruct δ π₁ (.id x))
    (hf : Nonempty f.InvStruct) : Nonempty δ.InvStruct := by
  obtain ⟨I⟩ := nonempty_invStruct_of_isPullbackSquare hp hf
  have := isIso_homMk_of_invStruct I
  refine nonempty_invStruct_of_isIso_homMk δ ?_
  have hd := (Truncated.HomotopyCategory.homMk_comp_homMk d.toTruncated).trans
    (Truncated.HomotopyCategory.homMk_id _)
  rw [← IsIso.eq_comp_inv, Category.id_comp] at hd
  rw [hd]
  infer_instance

/-- **Every kernel pair has a diagonal.** -/
theorem exists_diagonal {x y p : X _⦋0⦌} {f : Edge x y} {π₁ π₂ : Edge p x} {h : Edge p y}
    {τ₁ : Edge.CompStruct π₁ f h} {τ₂ : Edge.CompStruct π₂ f h} (hp : IsPullbackSquare τ₁ τ₂) :
    ∃ (δ : Edge x p) (d₁ : Edge.CompStruct δ π₁ (.id x)) (d₂ : Edge.CompStruct δ π₂ (.id x))
      (k : Edge.CompStruct δ h f) (t₁ t₂ : X _⦋3⦌),
      (X.δ 0 t₁ = τ₁.simplex ∧ X.δ 1 t₁ = X.σ 0 f.edge ∧ X.δ 2 t₁ = k.simplex ∧
        X.δ 3 t₁ = d₁.simplex) ∧
      X.δ 0 t₂ = τ₂.simplex ∧ X.δ 1 t₂ = X.σ 0 f.edge ∧ X.δ 2 t₂ = k.simplex ∧
        X.δ 3 t₂ = d₂.simplex :=
  exists_arrow_to_pullback hp (Edge.CompStruct.idComp f) (Edge.CompStruct.idComp f)

end ComplementaryLemmas
