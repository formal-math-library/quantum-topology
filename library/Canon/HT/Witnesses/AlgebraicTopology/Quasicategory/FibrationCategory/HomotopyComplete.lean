import Canon.AlgebraicTopology.Quasicategory.FibrationCategory.HomotopyComplete
import Canon.AlgebraicTopology.Quasicategory.FibrationCategory.HomotopyComplete.Sanity

noncomputable section

open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed
open HT.Witnesses.AlgebraicTopology.Quasicategory.FibrationCategory.Basic.ThinTools
open HT.Witnesses.AlgebraicTopology.Quasicategory.FibrationCategory.Basic.Model
open SSet.HomotopyCompleteSanity

namespace HT.Witnesses.AlgebraicTopology.Quasicategory.FibrationCategory.HomotopyComplete

universe w u

section ThinMeets

variable {Q : SSet.{u}} (T : Thin Q)

/-- In a thin simplicial set, three edges `x ⟶ y ⟶ z`, `x ⟶ z` form a commutative triangle. -/
def thinCompStruct {x y z : Q _⦋0⦌} (f : Edge x y) (g : Edge y z) (h : Edge x z) :
    Edge.CompStruct f g h := by
  have hxy := rel_of_edge T f
  have hyz := rel_of_edge T g
  have hxz := rel_of_edge T h
  let φ : (Δ[2] : SSet.{u}) _⦋0⦌ → Q _⦋0⦌ := fun a => ![x, y, z] (stdSimplex.obj₀Equiv a)
  have hφ : ∀ e : (Δ[2] : SSet.{u}) _⦋1⦌, T.R (φ (vtx e 0)) (φ (vtx e 1)) := fun e => by
    have key : ∀ i j : Fin 3, i ≤ j → T.R (![x, y, z] i) (![x, y, z] j) := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact T.refl x
      · exact hxy
      · exact hxz
      · exact absurd hij (show ¬ (1 : Fin 3) ≤ 0 by decide)
      · exact T.refl y
      · exact hyz
      · exact absurd hij (show ¬ (2 : Fin 3) ≤ 0 by decide)
      · exact absurd hij (show ¬ (2 : Fin 3) ≤ 1 by decide)
      · exact T.refl z
    simp only [φ]
    exact key (stdSimplex.obj₀Equiv (vtx e 0)) (stdSimplex.obj₀Equiv (vtx e 1)) <|
      stdSimplex.monotone_apply e <| Fin.zero_le 1
  have hv (j : Fin 3) : vtx (yonedaEquiv (T.lift φ hφ)) j = ![x, y, z] j := by
    rw [vtx_yonedaEquiv, T.lift_app]
    simp only [φ, Equiv.apply_symm_apply]
  refine Edge.CompStruct.mk (yonedaEquiv (T.lift φ hφ)) ?_ ?_ ?_
  · refine Sep.ext T.sep fun i => ?_
    rw [show Q.δ 2 _ = Q.map (SimplexCategory.δ 2).op _ from rfl, vtx_map, hv]
    fin_cases i
    · exact (vtx_edge f).1.symm
    · exact (vtx_edge f).2.symm
  · refine Sep.ext T.sep fun i => ?_
    rw [show Q.δ 0 _ = Q.map (SimplexCategory.δ 0).op _ from rfl, vtx_map, hv]
    fin_cases i
    · exact (vtx_edge g).1.symm
    · exact (vtx_edge g).2.symm
  · refine Sep.ext T.sep fun i => ?_
    rw [show Q.δ 1 _ = Q.map (SimplexCategory.δ 1).op _ from rfl, vtx_map, hv]
    fin_cases i
    · exact (vtx_edge h).1.symm
    · exact (vtx_edge h).2.symm

/-- In a thin simplicial set, a commutative square `x' ⟶ x ⟶ y`, `x' ⟶ y' ⟶ y` whose corner
`x'` lies above every common lower bound of `x` and `y'` is a pullback square. -/
theorem isPullbackSquare_of_thin {x' x y' y : Q _⦋0⦌} {f' : Edge x' y'} {v : Edge y' y}
    {u : Edge x' x} {f : Edge x y} {h : Edge x' y} (τ₁ : Edge.CompStruct f' v h)
    (τ₂ : Edge.CompStruct u f h) (hx' : ∀ z, T.R z x → T.R z y' → T.R z x') :
    IsPullbackSquare τ₁ τ₂ := by
  have hf := vtx_edge f
  have hv := vtx_edge v
  have hh := vtx_edge h
  have hk (k : (Λ[2, 2] : SSet.{u}) _⦋0⦌) : T.R x' ((hornCospan f v).app _ k) := by
    obtain ⟨j, rfl⟩ | ⟨j, rfl⟩ := horn₂₂_vertex k
    · rw [hornCospan_ι₀₂]; fin_cases j
      · change T.R x' (vtx f.edge 0); rw [hf.1]; exact rel_of_edge T u
      · change T.R x' (vtx f.edge 1); rw [hf.2]; exact rel_of_edge T h
    · rw [hornCospan_ι₁₂]; fin_cases j
      · change T.R x' (vtx v.edge 0); rw [hv.1]; exact rel_of_edge T f'
      · change T.R x' (vtx v.edge 1); rw [hv.2]; exact rel_of_edge T h
  let c := mkCone (hornCospan f v) T x' hk
  have hc : coneApex c = x' := coneApex_mkCone _ _ _ _
  have hσ (j : Fin 3) : vtx (Q.σ 0 h.edge) j = if j = 2 then y else x' := by
    rw [show Q.σ 0 h.edge = Q.map (SimplexCategory.σ 0).op h.edge from rfl, vtx_map]
    fin_cases j
    · exact hh.1
    · exact hh.1
    · exact hh.2
  have sq (e : Δ[1] ⟶ Λ[2, 2]) (i : Fin 2) (s : Q _⦋2⦌) (s₀ : vtx s 0 = x')
      (s₁ : vtx s 1 = if i = 0 then (hornCospan f v).app _
        (e.app _ (stdSimplex.obj₀Equiv.symm 0)) else x')
      (s₂ : vtx s 2 = (hornCospan f v).app _ (e.app _ (stdSimplex.obj₀Equiv.symm 1))) :
      squareTriangle (coneSquare c e) i = s :=
    Sep.ext T.sep fun j => by
      rw [vtx_squareTriangle]
      fin_cases j
      · exact (coneSquare_app_zero c e _).trans (hc.trans s₀.symm)
      · fin_cases i
        · exact (coneSquare_app_one c e _).trans s₁.symm
        · exact (coneSquare_app_zero c e _).trans (hc.trans s₁.symm)
      · exact (coneSquare_app_one c e _).trans s₂.symm
  have t₁ := vtx_compStruct τ₁
  have t₂ := vtx_compStruct τ₂
  refine ⟨c, sq _ 0 _ ?_ ?_ ?_, sq _ 1 _ ?_ ?_ ?_, sq _ 0 _ ?_ ?_ ?_, sq _ 1 _ ?_ ?_ ?_,
    isLimitCone_of_thin _ T c fun w => ?_⟩
  · exact t₂.1
  · exact t₂.2.1.trans ((hornCospan_ι₀₂ f v 0).trans hf.1).symm
  · exact t₂.2.2.trans ((hornCospan_ι₀₂ f v 1).trans hf.2).symm
  · exact hσ 0
  · exact hσ 1
  · exact (hσ 2).trans ((hornCospan_ι₀₂ f v 1).trans hf.2).symm
  · exact t₁.1
  · exact t₁.2.1.trans ((hornCospan_ι₁₂ f v 0).trans hv.1).symm
  · exact t₁.2.2.trans ((hornCospan_ι₁₂ f v 1).trans hv.2).symm
  · exact hσ 0
  · exact hσ 1
  · exact (hσ 2).trans ((hornCospan_ι₁₂ f v 1).trans hv.2).symm
  · have h₁ := rel_coneApex T w (horn₂₂.ι₀₂.app _ (stdSimplex.obj₀Equiv.symm 0))
    have h₂ := rel_coneApex T w (horn₂₂.ι₁₂.app _ (stdSimplex.obj₀Equiv.symm 0))
    rw [hornCospan_ι₀₂, hf.1] at h₁
    rw [hornCospan_ι₁₂, hv.1] at h₂
    rw [hc]
    exact hx' _ h₁ h₂

/-- In a thin simplicial set, the corner of a pullback square lies above every vertex below the
other three corners. -/
theorem rel_corner_of_isPullbackSquare {x' x y' y : Q _⦋0⦌} {f' : Edge x' y'} {v : Edge y' y}
    {u : Edge x' x} {f : Edge x y} {h : Edge x' y} {τ₁ : Edge.CompStruct f' v h}
    {τ₂ : Edge.CompStruct u f h} (hsq : IsPullbackSquare τ₁ τ₂) (z : Q _⦋0⦌)
    (hzx : T.R z x) (hzy' : T.R z y') (hzy : T.R z y) : T.R z x' := by
  obtain ⟨c, e₁, -, -, -, hc⟩ := hsq
  have hf := vtx_edge f
  have hv := vtx_edge v
  have happ : coneApex c = x' := by
    have := congrArg (fun s => vtx s 0) e₁
    simp only [vtx_squareTriangle] at this
    exact (coneSquare_app_zero c _ _).symm.trans (this.trans (vtx_compStruct τ₂).1)
  have hk (k : (Λ[2, 2] : SSet.{u}) _⦋0⦌) : T.R z ((hornCospan f v).app _ k) := by
    obtain ⟨j, rfl⟩ | ⟨j, rfl⟩ := horn₂₂_vertex k
    · rw [hornCospan_ι₀₂]; fin_cases j
      · change T.R _ (vtx f.edge 0); rw [hf.1]; exact hzx
      · change T.R _ (vtx f.edge 1); rw [hf.2]; exact hzy
    · rw [hornCospan_ι₁₂]; fin_cases j
      · change T.R _ (vtx v.edge 0); rw [hv.1]; exact hzy'
      · change T.R _ (vtx v.edge 1); rw [hv.2]; exact hzy
  have h₁ := rel_apex_of_isLimitCone T hc (mkCone (hornCospan f v) T z hk)
  rwa [coneApex_mkCone, happ] at h₁

/-- Example 7.5.9 on a thin quasi-category with a final vertex `e`, antisymmetric relation and
binary meets: the edges with equal endpoints (the invertible maps) as weak equivalences and all
edges as fibrations form an ∞-category with weak equivalences and fibrations. -/
theorem isFibrationCategory_thinData [Q.Quasicategory] (e : Q _⦋0⦌) (he : ∀ x, T.R x e)
    (hanti : ∀ a b, T.R a b → T.R b a → a = b)
    (hmeet : ∀ a b, ∃ m, T.R m a ∧ T.R m b ∧ ∀ z, T.R z a → T.R z b → T.R z m) :
    (thinData e).IsFibrationCategory where
  quasicategory := inferInstance
  isHomTerminal := isHomTerminal_of_thin T e he
  id_mem _ := Set.mem_univ _
  comp_mem := by intros; exact Set.mem_univ _
  exists_isPullbackSquare := by
    intro x y y' f v _ _ _ _
    obtain ⟨m, hmx, hmy', hmax⟩ := hmeet x y'
    let f' := thinEdge T hmy'
    let u := thinEdge T hmx
    let h := thinEdge T (T.trans hmx (rel_of_edge T f))
    exact ⟨m, f', u, h, thinCompStruct T f' v h, thinCompStruct T u f h,
      isPullbackSquare_of_thin T _ _ hmax⟩
  mem_of_isPullbackSquare := by intros; exact Set.mem_univ _
  id_mem_weakEquivalences x := by
    show vtx (Edge.id x).edge 0 = vtx (Edge.id x).edge 1
    rw [(vtx_edge (Edge.id x)).1, (vtx_edge (Edge.id x)).2]
  twoOutOfThree := by
    intro x y z f g h _
    have ew {a b : Q _⦋0⦌} (k : Edge a b) : k.edge ∈ (thinData e).weakEquivalences ↔ a = b := by
      show vtx k.edge 0 = vtx k.edge 1 ↔ _
      rw [(vtx_edge k).1, (vtx_edge k).2]
    simp only [ew]
    exact ⟨fun h₁ h₂ => h₁.trans h₂, fun h₁ h₂ => h₁.symm.trans h₂,
      fun h₁ h₂ => h₂.trans h₁.symm⟩
  weakEquivalences_of_isPullbackSquare := by
    intro x' x y' y f' v u f h τ₁ τ₂ hsq _ hw _ _ _
    have ew {a b : Q _⦋0⦌} (k : Edge a b) : k.edge ∈ (thinData e).weakEquivalences ↔ a = b := by
      show vtx k.edge 0 = vtx k.edge 1 ↔ _
      rw [(vtx_edge k).1, (vtx_edge k).2]
    rw [ew] at hw ⊢
    subst hw
    refine hanti _ _ (rel_of_edge T f') ?_
    exact rel_corner_of_isPullbackSquare T hsq y' (rel_of_edge T v) (T.refl _) (rel_of_edge T v)
  factorization := by
    intro x y f _
    refine ⟨x, Edge.id x, f, ?_, Set.mem_univ _, ⟨Edge.CompStruct.idComp f⟩⟩
    show vtx (Edge.id x).edge 0 = vtx (Edge.id x).edge 1
    rw [(vtx_edge (Edge.id x)).1, (vtx_edge (Edge.id x)).2]

end ThinMeets

section Localization

/-- The hom-categories of `QCat`. -/
local instance homCategoryQCat (a b : QCat.{u}) : Category (a ⟶ b) :=
  Bicategory.homCategory a b

/-- An edge of the 2-truncation of a thin simplicial set lies over the relation. -/
theorem rel_of_truncEdge {K : SSet.{u}} (T : Thin K) {x y : K _⦋0⦌}
    (e : Truncated.Edge (X := (truncation 2).obj K) x y) : T.R x y := by
  rcases e with ⟨e, rfl, rfl⟩
  exact (congrArg₂ T.R (δ_one_eq_vtx (X := K) e) (δ_zero_eq_vtx (X := K) e)).mpr (T.rel e)

open Truncated in
/-- A morphism of the homotopy category of a thin simplicial set lies over the relation. -/
theorem rel_of_hoHom {K : SSet.{u}} (T : Thin K)
    {a b : ((truncation 2).obj K).HomotopyCategory} (φ : a ⟶ b) : T.R a.as.as b.as.as := by
  let W : MorphismProperty ((truncation 2).obj K).HomotopyCategory :=
    fun a b _ => T.R a.as.as b.as.as
  have : W.ContainsIdentities := ⟨fun a => T.refl _⟩
  have : W.IsStableUnderComposition := ⟨fun _ _ h₁ h₂ => T.trans h₁ h₂⟩
  have : W.IsMultiplicative := {}
  have hW := HomotopyCategory.morphismProperty_eq_top (W := W) (fun e => rel_of_truncEdge T e)
  have h : W φ := by rw [hW]; trivial
  exact h

/-- A 2-cell `f ⟶ g` of `QCat` into a thin quasi-category is a pointwise inequality. -/
theorem rel_of_twoCell {A B : QCat.{u}} (T : Thin B.obj) {f g : A ⟶ B} (α : f ⟶ g)
    (k : A.obj _⦋0⦌) : T.R (f.hom.app _ k) (g.hom.app _ k) :=
  rel_of_hoHom ((expIhom A.obj B.obj).thin T) (CatEnrichedOrdinary.Hom.base α) k

/-- (ii) for the nerve of a partial order with the identities as weak equivalences: for every
localisation `γ` at the weak equivalences, an edge is a weak equivalence iff `γ` inverts it. -/
theorem mem_weakEquivalences_iff_inverts {P : Type u} [PartialOrder P] (e₀ : (nerve P) _⦋0⦌)
    (L : QCat.{u}) (γ : (⟨nerve P, inferInstance⟩ : QCat.{u}) ⟶ L)
    (hγ : QCat.IsLocalization γ (thinData e₀).weakEquivalences) (e : (nerve P) _⦋1⦌) :
    e ∈ (thinData e₀).weakEquivalences ↔
      QCat.Inverts (C := ⟨nerve P, inferInstance⟩) {e} γ := by
  let C : QCat.{u} := ⟨nerve P, inferInstance⟩
  constructor
  · intro he x y e' he'
    refine ((hγ L).2.2 γ).1 ⟨𝟙 L, ⟨Bicategory.rightUnitor γ⟩⟩ e' ?_
    rw [Set.mem_singleton_iff.1 he']
    exact he
  · intro hinv
    have hid : QCat.Inverts (thinData e₀).weakEquivalences (𝟙 C) := by
      intro x y e' he'
      have hxy : x = y := by
        have h : vtx e'.edge 0 = vtx e'.edge 1 := he'
        rwa [(vtx_edge e').1, (vtx_edge e').2] at h
      subst hxy
      have : e' = Edge.id x := Edge.ext (Sep.ext (thinNerve P).sep fun i => by
        fin_cases i
        · exact (vtx_edge e').1.trans (vtx_edge (Edge.id x)).1.symm
        · exact (vtx_edge e').2.trans (vtx_edge (Edge.id x)).2.symm)
      subst this
      have h0 : Truncated.HomotopyCategory.homMk (Edge.id x).toTruncated = 𝟙 _ :=
        (congrArg _ (Edge.toTruncated_id x)).trans (Truncated.HomotopyCategory.homMk_id _)
      have : IsIso (Truncated.HomotopyCategory.homMk (Edge.id x).toTruncated) := by
        rw [h0]
        infer_instance
      exact @Functor.map_isIso _ _ _ _ _ _ _ _ this
    obtain ⟨r, ⟨α⟩⟩ := ((hγ C).2.2 (𝟙 C)).2 hid
    have hr (a : (nerve P) _⦋0⦌) : r.hom.app _ (γ.hom.app _ a) = a :=
      nerveEquiv.injective (le_antisymm (rel_of_twoCell (thinNerve P) α.hom a)
        (rel_of_twoCell (thinNerve P) α.inv a))
    have h : IsIso ((hoFunctor.map r.hom).toFunctor.map ((hoFunctor.map γ.hom).toFunctor.map
        (Truncated.HomotopyCategory.homMk (Edge.mk' e).toTruncated))) := by
      have := hinv (Edge.mk' e) rfl
      infer_instance
    have h₁ : (thinNerve P).R (r.hom.app _ (γ.hom.app _ (vtx e 1)))
        (r.hom.app _ (γ.hom.app _ (vtx e 0))) := by
      have := rel_of_hoHom (thinNerve P) (@CategoryTheory.inv _ _ _ _ _ h)
      rw [← δ_one_eq_vtx, ← δ_zero_eq_vtx]
      exact this
    rw [hr, hr] at h₁
    exact nerveEquiv.injective (le_antisymm ((thinNerve P).rel e) h₁)

end Localization

section Diagrams

variable (P : Type u) [CompleteLattice P] (K : SSet.{u})

/-- `Hom(K, N(P))`, thin over the pointwise order. -/
abbrev thinFun : Thin ((ihom K).obj (nerve P)) := (expIhom K (nerve P)).thin (thinNerve P)

theorem ev_diagramVertex_const (k : K _⦋0⦌) :
    (expIhom K (nerve P)).ev k (diagramVertex (const (vert (⊤ : P)) : K ⟶ nerve P)) =
      vert ⊤ :=
  ((expIhom K (nerve P)).ev_vert _ k).trans (const_app_zero _ _)

/-- The fibrewise structure on `Hom(K, N(P))` is Example 7.5.9's data for the pointwise order. -/
theorem fibrewiseData_eq :
    FibrationData.mk (diagramVertex (const (thinData (vert (⊤ : P))).final : K ⟶ nerve P))
      ((thinData (vert (⊤ : P))).fibrewiseWeakEquivalences K)
      ((thinData (vert (⊤ : P))).fibrewiseFibrations K) =
    thinData (diagramVertex (const (vert (⊤ : P)) : K ⟶ nerve P)) := by
  have hW : (thinData (vert (⊤ : P))).fibrewiseWeakEquivalences K =
      {s | vtx s 0 = vtx s 1} := by
    ext φ
    constructor
    · intro h
      refine (expIhom K (nerve P)).ext₀ (thinNerve P).sep fun k => ?_
      have h' : vtx ((evalAt _ k).app _ φ) 0 = vtx ((evalAt _ k).app _ φ) 1 := h k
      rw [← vtx_app, ← vtx_app] at h'
      rwa [evalAt, lift_const_ev_app, lift_const_ev_app] at h'
    · intro h k
      show vtx _ 0 = vtx _ 1
      rw [← vtx_app, ← vtx_app]
      exact congrArg _ h
  have hF : (thinData (vert (⊤ : P))).fibrewiseFibrations K = Set.univ :=
    Set.eq_univ_of_forall fun _ _ => Set.mem_univ _
  rw [hW, hF]
  rfl

/-- (iii): `Hom(K, N(P))` with the pointwise structure is an ∞-category with weak equivalences
and fibrations (`IsFibrationCategory`). -/
theorem isFibrationCategory_fun :
    (thinData (diagramVertex (const (vert (⊤ : P)) : K ⟶ nerve P))).IsFibrationCategory := by
  let E := expIhom K (nerve P)
  refine isFibrationCategory_thinData (thinFun P K) _ (fun x k => ?_) (fun a b h₁ h₂ => ?_)
    (fun a b => ?_)
  · show (thinNerve P).R _ _
    rw [ev_diagramVertex_const]
    exact rel_top _
  · exact E.ext₀ (thinNerve P).sep fun k => nerveEquiv.injective (le_antisymm (h₁ k) (h₂ k))
  · let g : K ⟶ nerve P := (thinNerve P).lift
      (fun k => vert (nerveEquiv (E.ev k a) ⊓ nerveEquiv (E.ev k b))) fun e => by
        change nerveEquiv (vert _) ≤ nerveEquiv (vert _)
        simp only [vert, Equiv.apply_symm_apply]
        exact inf_le_inf (E.rel_ev (thinNerve P) a e) (E.rel_ev (thinNerve P) b e)
    have hg (k : K _⦋0⦌) : nerveEquiv (E.ev k (E.vert g)) =
        nerveEquiv (E.ev k a) ⊓ nerveEquiv (E.ev k b) := by
      rw [ExpData.ev_vert, (thinNerve P).lift_app]
      simp only [vert, Equiv.apply_symm_apply]
    refine ⟨E.vert g, fun k => ?_, fun k => ?_, fun z hza hzb k => ?_⟩
    · change nerveEquiv _ ≤ nerveEquiv _
      rw [hg]
      exact inf_le_left
    · change nerveEquiv _ ≤ nerveEquiv _
      rw [hg]
      exact inf_le_right
    · change nerveEquiv _ ≤ nerveEquiv _
      rw [hg]
      exact le_inf (hza k) (hzb k)

end Diagrams

/-- Example 7.7.3 and Definition 7.9.4: the nerve of a complete lattice `P`, with the structure
`thinData (vert ⊤)`, in which the invertible maps are the identities, is `w`-hereditary. -/
theorem isHereditary_completeLattice (P : Type u) [CompleteLattice P] :
    FibrationData.IsHereditary.{w} (thinData (vert (⊤ : P))) where
  isHomotopyComplete := isHomotopyComplete_completeLattice P
  mem_weakEquivalences_iff L γ hγ e := mem_weakEquivalences_iff_inverts _ L γ hγ e
  isFibrationCategory_fibrewise I _ _ _ := by
    rw [fibrewiseData_eq]
    exact isFibrationCategory_fun P (nerve I)

/-- Cisinski, Definition 7.9.4, with Example 7.7.3: `N(ℕ∞)`, with final object `∞` and the
structure `thinData (vert ⊤)`, is a `w`-hereditary ∞-category with weak equivalences and
fibrations: homotopy complete (infima of all families), weak equivalences the maps its
localisations invert, and fibrewise structures on `Hom(N(I), N(ℕ∞))` (pointwise minima as
pull-backs). This is the special case `P = ℕ∞` of `isHereditary_completeLattice`. -/
theorem hered_enat : FibrationData.IsHereditary.{w} (thinData (vert (⊤ : ℕ∞))) :=
  isHereditary_completeLattice ℕ∞

end HT.Witnesses.AlgebraicTopology.Quasicategory.FibrationCategory.HomotopyComplete
