import Canon.Lemmas.HigherCat.PathArrow
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.FibreClasses

/-!
# Reversing the paths of arrows

A point of a space of arrows of `HigherCat` has paths from the ends of its arrow to the two
objects; a point of a homotopy fibre of `Canon.SimplicialSpace` has them from the objects to the
ends. Reversing the paths matches the path components of the two, when the levels are Kan.

## Main definitions and results

* `HigherCat.Bridge.IsReversal t s`: `s` is `t` with its paths reversed.
* `HigherCat.Bridge.reversalEquiv`: the bijection of path components.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open Canon Canon.PathGroupoid

namespace HigherCat.Bridge

/-- The edge of a map out of the interval. -/
noncomputable def pathToEdge {K : SSet.{0}} (p : Δ[1] ⟶ K) {a b : K _⦋0⦌}
    (h₀ : intervalVertex 0 ≫ p = SSet.const a) (h₁ : intervalVertex 1 ≫ p = SSet.const b) :
    SSet.Edge a b :=
  (edgeOfEndpoints p h₀ h₁).ofEq (SSet.yonedaEquiv_const a) (SSet.yonedaEquiv_const b)

/-- The edge of a map out of the interval, as a simplex. -/
theorem pathToEdge_edge {K : SSet.{0}} (p : Δ[1] ⟶ K) {a b : K _⦋0⦌}
    (h₀ : intervalVertex 0 ≫ p = SSet.const a) (h₁ : intervalVertex 1 ≫ p = SSet.const b) :
    (pathToEdge p h₀ h₁).edge = SSet.yonedaEquiv p :=
  rfl

/-- A commutative square of classes depends only on the simplices of its four sides. -/
theorem square_congr {K : SSet.{0}} [SSet.KanComplex K] {x y z w x' y' z' w' : K _⦋0⦌}
    {a : SSet.Edge x y} {b : SSet.Edge y w} {c : SSet.Edge x z} {d : SSet.Edge z w}
    {a' : SSet.Edge x' y'} {b' : SSet.Edge y' w'} {c' : SSet.Edge x' z'} {d' : SSet.Edge z' w'}
    (h : cls a ≫ cls b = cls c ≫ cls d) (ha : a.edge = a'.edge) (hb : b.edge = b'.edge)
    (hc : c.edge = c'.edge) (hd : d.edge = d'.edge) :
    cls a' ≫ cls b' = cls c' ≫ cls d' := by
  obtain rfl : x = x' := a.src_eq.symm.trans ((congrArg _ ha).trans a'.src_eq)
  obtain rfl : w = w' := b.tgt_eq.symm.trans ((congrArg _ hb).trans b'.tgt_eq)
  obtain ⟨r, hr⟩ := cls_surjective (cls a ≫ cls b)
  exact (triangle_congr (c' := r) hr.symm ha hb rfl).trans
    (triangle_congr (c' := r) (h.symm.trans hr.symm) hc hd rfl).symm

/-- The path of a square at an end of its first interval. -/
theorem homotopyEdge_edge_of_restrict {K : SSet.{0}} (H : (Δ[1] : SSet.{0}) ⊗ Δ[1] ⟶ K) (j : Fin 2)
    (γ : Δ[1] ⟶ K) (h : intervalVertex j ▷ Δ[1] ≫ H = snd _ _ ≫ γ) :
    (homotopyEdge H (SSet.stdSimplex.obj₀Equiv.symm j)).edge = SSet.yonedaEquiv γ := by
  have e₁ : (SSet.stdSimplex.objMk₁.{0} (n := 1) 1 : (Δ[1] : SSet.{0}) _⦋1⦌) =
      SSet.yonedaEquiv (𝟙 Δ[1]) := by
    refine SSet.stdSimplex.objEquiv.injective ?_
    ext i; fin_cases i <;> rfl
  have e₀ : (Δ[1] : SSet.{0}).σ 0 (SSet.stdSimplex.obj₀Equiv.symm j) =
      (intervalVertex j).app (op ⦋1⦌)
        (SSet.yonedaEquiv (SSet.stdSimplex.isTerminalObj₀.from Δ[1])) :=
    SSet.stdSimplex.objEquiv.injective (by ext i; fin_cases i <;> rfl)
  rw [homotopyEdge_edge, e₀, e₁]
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋1⦌))
    ((SSet.yonedaEquiv (SSet.stdSimplex.isTerminalObj₀.from Δ[1]),
      SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{0}))) : ((Δ[0] : SSet.{0}) ⊗ Δ[1]).obj (op ⦋1⦌))).trans ?_
  exact (SSet.yonedaEquiv_comp (𝟙 _) γ).symm.trans (congrArg _ (Category.id_comp γ))

/-- A family of paths in the interval restricts at an end to the path there. -/
theorem intervalVertex_whiskerRight_uncurry {K : SSet.{0}}
    (ψ : (Δ[1] : SSet.{0}) ⟶ pathSpace K) (j : Fin 2) (γ : Δ[1] ⟶ K)
    (h : intervalVertex j ≫ ψ = pathSpace.ofHom γ) :
    intervalVertex j ▷ Δ[1] ≫ (β_ _ _).hom ≫ MonoidalClosed.uncurry ψ = snd _ _ ≫ γ := by
  have h' := MonoidalClosed.uncurry_natural_left (intervalVertex j) ψ
  rw [h, pathSpace.ofHom, MonoidalClosed.uncurry_curry] at h'
  rw [← Category.assoc, BraidedCategory.braiding_naturality_left, Category.assoc, ← h',
    ← Category.assoc]
  exact congrArg (· ≫ γ) (CartesianMonoidalCategory.braiding_hom_fst _ _)

variable {Z : SimplicialObject SSet.{0}} [∀ a, SSet.KanComplex (Z.obj a)]
  {x y : (Z _⦋0⦌) _⦋0⦌}

/-- The vertex `s` of the homotopy fibre is the point `t` of the space of arrows with its paths
reversed. -/
def IsReversal (t : (mapSpace Z x y) _⦋0⦌)
    (s : (SimplicialSpace.vertexFibre Z (a := ⦋1⦌) ![x, y]) _⦋0⦌) : Prop :=
  ∃ (P : Fin 2 → (Δ[1] ⟶ Z _⦋0⦌))
    (h₀ : ∀ i, intervalVertex 0 ≫ P i =
      SSet.const ((SimplicialSpace.vertexMap Z ⦋1⦌ i).app _ s.simplex))
    (h₁ : ∀ i, intervalVertex 1 ≫ P i = SSet.const (![x, y] i)),
    t = SSet.yonedaEquiv
        (mapSpace.pathPoint Z s.simplex (P 0) (P 1) (h₀ 0) (h₁ 0) (h₀ 1) (h₁ 1)) ∧
      ∀ i, cls (SimplicialSpace.VertexFibreSimplex.edge s i) ≫
        cls (pathToEdge (P i) (h₀ i) (h₁ i)) = 𝟙 _

/-- Every point of the space of arrows has a reversal. -/
theorem exists_isReversal (t : (mapSpace Z x y) _⦋0⦌) : ∃ s, IsReversal t s := by
  obtain ⟨a, p, q, hp₀, hp₁, hq₀, hq₁, ht⟩ :=
    mapSpace.exists_eq_pathPoint Z (SSet.yonedaEquiv.symm t)
  let P : Fin 2 → (Δ[1] ⟶ Z _⦋0⦌) := ![p, q]
  have h₀ : ∀ i, intervalVertex 0 ≫ P i =
      SSet.const ((SimplicialSpace.vertexMap Z ⦋1⦌ i).app _ a) := Fin.forall_fin_two.2 ⟨hp₀, hq₀⟩
  have h₁ : ∀ i, intervalVertex 1 ≫ P i = SSet.const (![x, y] i) :=
    Fin.forall_fin_two.2 ⟨hp₁, hq₁⟩
  choose e _ he using fun i => exists_symm (pathToEdge (P i) (h₀ i) (h₁ i))
  refine ⟨{ simplex := a
            path := fun i => edgePath (e i)
            path_zero := fun i => edgePath_zero (e i)
            path_one := fun i => edgePath_one (e i) }, P, h₀, h₁,
    (SSet.yonedaEquiv.apply_symm_apply t).symm.trans (congrArg SSet.yonedaEquiv ht), fun i => ?_⟩
  refine Eq.trans ?_ (he i)
  exact congrArg (fun r => cls r ≫ _) (SSet.Edge.ext (pathEdge_edgePath (e i) _ _))

/-- Every vertex of the homotopy fibre is a reversal. -/
theorem exists_isReversal_left (s : (SimplicialSpace.vertexFibre Z (a := ⦋1⦌) ![x, y]) _⦋0⦌) :
    ∃ t, IsReversal t s := by
  choose g hg _ using fun i => exists_symm (SimplicialSpace.VertexFibreSimplex.edge s i)
  refine ⟨_, fun i => SSet.yonedaEquiv.symm (g i).edge,
    fun i => intervalVertex_zero_comp_edge (g i), fun i => intervalVertex_one_comp_edge (g i),
    rfl, fun i => ?_⟩
  refine Eq.trans ?_ (hg i)
  exact congrArg (_ ≫ cls ·) (SSet.Edge.ext (Equiv.apply_symm_apply _ _))

/-- Reversals of the ends of an edge are related. -/
theorem related_of_isReversal {t t' : (mapSpace Z x y) _⦋0⦌} (E : SSet.Edge t t')
    {s s' : (SimplicialSpace.vertexFibre Z (a := ⦋1⦌) ![x, y]) _⦋0⦌} (h : IsReversal t s)
    (h' : IsReversal t' s') : SimplicialSpace.VertexFibreSimplex.Related s s' := by
  obtain ⟨P, hP₀, hP₁, ht, hs⟩ := h
  obtain ⟨P', hP₀', hP₁', ht', hs'⟩ := h'
  let φ : Δ[1] ⟶ mapSpace Z x y := SSet.yonedaEquiv.symm E.edge
  have φ₀ : intervalVertex 0 ≫ φ =
      mapSpace.pathPoint Z s.simplex (P 0) (P 1) (hP₀ 0) (hP₁ 0) (hP₀ 1) (hP₁ 1) := by
    exact (intervalVertex_zero_comp_edge E).trans ((congrArg SSet.const ht).trans
      (eq_const_yonedaEquiv _).symm)
  have φ₁ : intervalVertex 1 ≫ φ =
      mapSpace.pathPoint Z s'.simplex (P' 0) (P' 1) (hP₀' 0) (hP₁' 0) (hP₀' 1) (hP₁' 1) := by
    exact (intervalVertex_one_comp_edge E).trans ((congrArg SSet.const ht').trans
      (eq_const_yonedaEquiv _).symm)
  let σ : Δ[1] ⟶ Z _⦋1⦌ := φ ≫ hoPullback.fst _ _
  have σ₀ : intervalVertex 0 ≫ σ = SSet.const s.simplex := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) φ₀).trans ?_)
    exact hoPullback.mk_fst _ _ _ _ _
  have σ₁ : intervalVertex 1 ≫ σ = SSet.const s'.simplex := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) φ₁).trans ?_)
    exact hoPullback.mk_fst _ _ _ _ _
  let e := pathToEdge σ σ₀ σ₁
  refine ⟨e, fun i => ?_⟩
  let ψ : Δ[1] ⟶ pathSpace (Z _⦋0⦌ ⊗ Z _⦋0⦌) := φ ≫ hoPullback.path _ _
  let π : Z _⦋0⦌ ⊗ Z _⦋0⦌ ⟶ Z _⦋0⦌ := ![fst _ _, snd _ _] i
  let H : (Δ[1] : SSet.{0}) ⊗ Δ[1] ⟶ Z _⦋0⦌ := (β_ _ _).hom ≫ MonoidalClosed.uncurry ψ ≫ π
  have hπ : ∀ {W : SSet.{0}} (f g : W ⟶ Z _⦋0⦌), lift f g ≫ π = ![f, g] i := fun {W} f g => by
    fin_cases i
    · exact lift_fst _ _
    · exact lift_snd _ _
  have incl : ∀ j : Fin 2, lift (𝟙 Δ[1]) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm j)) ≫
      (β_ _ _).hom = pathSpace.incl Δ[1] j := fun j => by
    ext : 1 <;> simp [pathSpace.incl]
  have bottom : SSet.ι₀ ≫ H = σ ≫ SimplicialSpace.vertexMap Z ⦋1⦌ i := by
    change lift (𝟙 _) (SSet.const _) ≫ (β_ _ _).hom ≫ _ = _
    rw [reassoc_of% (incl 0), ← Category.assoc (pathSpace.incl _ _), ← pathSpace.comp_ev]
    refine (congrArg (· ≫ π) ((Category.assoc _ _ _).trans ((congrArg (φ ≫ ·)
      (hoPullback.condition₀ _ _).symm).trans (Category.assoc _ _ _).symm))).trans ?_
    refine (Category.assoc _ _ _).trans (congrArg (σ ≫ ·) ((hπ _ _).trans ?_))
    fin_cases i <;> rfl
  have top : SSet.ι₁ ≫ H = SSet.const (![x, y] i) := by
    change lift (𝟙 _) (SSet.const _) ≫ (β_ _ _).hom ≫ _ = _
    rw [reassoc_of% (incl 1), ← Category.assoc (pathSpace.incl _ _), ← pathSpace.comp_ev]
    refine (congrArg (· ≫ π) ((Category.assoc _ _ _).trans
      (congrArg (φ ≫ ·) (hoPullback.condition₁ _ _).symm))).trans ?_
    refine (Category.assoc _ _ _).trans ((congrArg (φ ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (hπ _ _)))).trans ?_)
    fin_cases i <;>
      exact ((congrArg (φ ≫ ·) (SSet.comp_const _ _)).trans (SSet.comp_const _ _))
  have side : ∀ (j : Fin 2) (γ : Fin 2 → (Δ[1] ⟶ Z _⦋0⦌)),
      intervalVertex j ≫ ψ = pathSpace.ofHom (lift (γ 0) (γ 1)) →
      (homotopyEdge H (SSet.stdSimplex.obj₀Equiv.symm j)).edge = SSet.yonedaEquiv (γ i) := by
    intro j γ hγ
    refine homotopyEdge_edge_of_restrict H j (γ i) ?_
    refine Eq.trans (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm)
      ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ π) (intervalVertex_whiskerRight_uncurry ψ j _ hγ)).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_))))
    refine (hπ _ _).trans ?_
    fin_cases i <;> rfl
  let d : SSet.Edge (X := (Δ[1] : SSet.{0})) (SSet.stdSimplex.obj₀Equiv.symm 0)
      (SSet.stdSimplex.obj₀Equiv.symm 1) :=
    SSet.Edge.mk (SSet.yonedaEquiv (𝟙 Δ[1]))
      (SSet.stdSimplex.objEquiv.injective (by ext j; fin_cases j; rfl))
      (SSet.stdSimplex.objEquiv.injective (by ext j; fin_cases j; rfl))
  have dmap : ∀ k : (Δ[1] : SSet.{0}) ⟶ Z _⦋0⦌, (d.map k).edge = SSet.yonedaEquiv k := fun k =>
    (SSet.yonedaEquiv_comp (𝟙 _) k).symm.trans (congrArg _ (Category.id_comp k))
  have key : cls (e.map (SimplicialSpace.vertexMap Z ⦋1⦌ i)) ≫
      cls (pathToEdge (P' i) (hP₀' i) (hP₁' i)) =
        cls (pathToEdge (P i) (hP₀ i) (hP₁ i)) ≫ cls (SSet.Edge.id (![x, y] i)) := by
    refine square_congr (homotopyEdge_natural H d) ?_ ?_ ?_ ?_
    · rw [dmap, bottom, SSet.yonedaEquiv_comp]; rfl
    · refine (side 1 P' ?_).trans rfl
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) φ₁).trans
        (hoPullback.mk_path _ _ _ _ _))
    · refine (side 0 P ?_).trans rfl
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) φ₀).trans
        (hoPullback.mk_path _ _ _ _ _))
    · rw [dmap, top]; exact SimplicialSpace.yonedaEquiv_const_edge _
  rw [cls_id, Category.comp_id] at key
  have : IsIso (cls (pathToEdge (P' i) (hP₀' i) (hP₁' i))) := IsGroupoid.all_isIso _
  rw [← cancel_mono (cls (pathToEdge (P' i) (hP₀' i) (hP₁' i))), Category.assoc, key, hs i, hs' i]

/-- Points with related reversals lie in one path component. -/
theorem π₀_mk_eq_of_related_isReversal {t t' : (mapSpace Z x y) _⦋0⦌}
    {s s' : (SimplicialSpace.vertexFibre Z (a := ⦋1⦌) ![x, y]) _⦋0⦌} (h : IsReversal t s)
    (h' : IsReversal t' s') (hr : SimplicialSpace.VertexFibreSimplex.Related s s') :
    SSet.π₀.mk t = SSet.π₀.mk t' := by
  obtain ⟨P, hP₀, hP₁, ht, hs⟩ := h
  obtain ⟨P', hP₀', hP₁', ht', hs'⟩ := h'
  obtain ⟨σ, hσ⟩ := hr
  have hsq : ∀ i, cls (σ.map (SimplicialSpace.vertexMap Z ⦋1⦌ i)) ≫
      cls (pathToEdge (P' i) (hP₀' i) (hP₁' i)) =
        cls (pathToEdge (P i) (hP₀ i) (hP₁ i)) ≫ cls (SSet.Edge.id (![x, y] i)) := fun i => by
    have : IsIso (cls (SimplicialSpace.VertexFibreSimplex.edge s i)) := IsGroupoid.all_isIso _
    rw [cls_id, Category.comp_id, ← cancel_epi (cls (SimplicialSpace.VertexFibreSimplex.edge s i)),
      ← Category.assoc, hσ i, hs i, hs' i]
  choose H hb ht₁ hl hr using fun i => exists_square _ _ _ _ (hsq i)
  have incl : ∀ j : Fin 2, pathSpace.incl Δ[1] j ≫ (β_ _ _).hom =
      lift (𝟙 Δ[1]) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm j)) := fun j => by
    ext : 1 <;> simp [pathSpace.incl]
  let ψ : Δ[1] ⟶ pathSpace (Z _⦋0⦌ ⊗ Z _⦋0⦌) :=
    MonoidalClosed.curry ((β_ _ _).hom ≫ lift (H 0) (H 1))
  let φ : Δ[1] ⟶ mapSpace Z x y :=
    hoPullback.mk (SSet.yonedaEquiv.symm σ.edge) (SSet.stdSimplex.isTerminalObj₀.from _) ψ
      (by
        rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry, reassoc_of% (incl 0), comp_lift,
          comp_lift]
        refine congrArg₂ lift ?_ ?_
        · exact (SSet.yonedaEquiv_symm_comp _ _).trans (hb 0).symm
        · exact (SSet.yonedaEquiv_symm_comp _ _).trans (hb 1).symm)
      (by
        rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry, reassoc_of% (incl 1), comp_lift,
          comp_lift, SSet.comp_const, SSet.comp_const]
        refine congrArg₂ lift ?_ ?_
        · refine Eq.trans ?_ (ht₁ 0).symm
          exact SSet.yonedaEquiv.injective ((SimplicialSpace.yonedaEquiv_const_edge x).trans
            (Equiv.apply_symm_apply _ _).symm)
        · refine Eq.trans ?_ (ht₁ 1).symm
          exact SSet.yonedaEquiv.injective ((SimplicialSpace.yonedaEquiv_const_edge y).trans
            (Equiv.apply_symm_apply _ _).symm))
  have endpoint : ∀ (j : Fin 2) (a : (Z _⦋1⦌) _⦋0⦌) (γ : Fin 2 → (Δ[1] ⟶ Z _⦋0⦌)) h₀ h₁ h₂ h₃,
      intervalVertex j ≫ SSet.yonedaEquiv.symm σ.edge = SSet.const a →
      (∀ i, intervalVertex j ▷ Δ[1] ≫ H i = snd _ _ ≫ γ i) →
      intervalVertex j ≫ φ = mapSpace.pathPoint Z (x := x) (y := y) a (γ 0) (γ 1) h₀ h₁ h₂ h₃ := by
    intro j a γ h₀ h₁ h₂ h₃ ha hγ
    refine (hoPullback.comp_mk _ _ _ _ _ _).trans (hoPullback.mk_congr _ _ ha
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_)
    rw [pathSpace.ofHom, ← MonoidalClosed.curry_natural_left, ← Category.assoc,
      BraidedCategory.braiding_naturality_right, Category.assoc, comp_lift, hγ, hγ, ← comp_lift,
      ← Category.assoc, CartesianMonoidalCategory.braiding_hom_snd]
  have hend : ∀ (j : Fin 2) (k : Fin 2), k ≠ j →
      (SSet.stdSimplex.δ k : (Δ[0] : SSet.{0}) ⟶ Δ[1]) = intervalVertex j := by
    intro j k hjk
    fin_cases j <;> fin_cases k <;>
      first
      | exact absurd rfl hjk
      | exact SSet.stdSimplex.δ_one_eq_const
      | exact SSet.stdSimplex.δ_zero_eq_const
  subst ht ht'
  refine SSet.π₀.sound ((pathToEdge φ
    ((endpoint 0 s.simplex P (hP₀ 0) (hP₁ 0) (hP₀ 1) (hP₁ 1) (intervalVertex_zero_comp_edge σ)
      fun i => ?_).trans (eq_const_yonedaEquiv _))
    ((endpoint 1 s'.simplex P' (hP₀' 0) (hP₁' 0) (hP₀' 1) (hP₁' 1)
      (intervalVertex_one_comp_edge σ) fun i => ?_).trans (eq_const_yonedaEquiv _))))
  · rw [← hend 0 1 (by decide), hl i, pathToEdge_edge, Equiv.symm_apply_apply]
  · rw [← hend 1 0 (by decide), hr i, pathToEdge_edge, Equiv.symm_apply_apply]

/-- The class of a reversal. -/
noncomputable def reversalClass (t : (mapSpace Z x y) _⦋0⦌) :
    SSet.π₀ (SimplicialSpace.vertexFibre Z (a := ⦋1⦌) ![x, y]) :=
  SSet.π₀.mk (exists_isReversal t).choose

/-- The bijection of path components given by reversing paths. -/
noncomputable def reversalEquiv :
    SSet.π₀ (mapSpace Z x y) ≃ SSet.π₀ (SimplicialSpace.vertexFibre Z (a := ⦋1⦌) ![x, y]) :=
  Equiv.ofBijective (SSet.π₀.lift reversalClass fun t t' E =>
      SimplicialSpace.π₀_mk_eq_of_related (related_of_isReversal E
        (exists_isReversal t).choose_spec (exists_isReversal t').choose_spec))
    ⟨fun u u' huu' => by
      obtain ⟨t, rfl⟩ := SSet.π₀.mk_surjective u
      obtain ⟨t', rfl⟩ := SSet.π₀.mk_surjective u'
      exact π₀_mk_eq_of_related_isReversal (exists_isReversal t).choose_spec
        (exists_isReversal t').choose_spec (SimplicialSpace.π₀_mk_eq_iff_related.1 huu'),
     fun c => by
      obtain ⟨s, rfl⟩ := SSet.π₀.mk_surjective c
      obtain ⟨t, ht⟩ := exists_isReversal_left s
      exact ⟨SSet.π₀.mk t, SimplicialSpace.π₀_mk_eq_of_related (related_of_isReversal
        (SSet.Edge.id t) (exists_isReversal t).choose_spec ht)⟩⟩

/-- The bijection sends a point to each of its reversals. -/
theorem reversalEquiv_mk {t : (mapSpace Z x y) _⦋0⦌}
    {s : (SimplicialSpace.vertexFibre Z (a := ⦋1⦌) ![x, y]) _⦋0⦌} (h : IsReversal t s) :
    reversalEquiv (SSet.π₀.mk t) = SSet.π₀.mk s :=
  SimplicialSpace.π₀_mk_eq_of_related
    (related_of_isReversal (SSet.Edge.id t) (exists_isReversal t).choose_spec h)

end HigherCat.Bridge
