import Canon.Lemmas.SimplicialPresheaf.Discrete

/-!
# Maps of smooth simplicial sets to constant ones

A map from a smooth simplicial set to a set, seen as a constant smooth simplicial set, is a function
of the connected components of its smooth singular complex. Hence weak equivalences of smooth
simplicial sets induce bijections on the maps to a set.
-/

open CategoryTheory Opposite Simplicial DiscretePresheaf
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas

/-- A set as a smooth simplicial set: constant in the cartesian space and in the simplex. -/
abbrev constantSmooth (T : Type) : SmoothSSet.{0} := (Functor.const CartesianSpaceᵒᵖ).obj (disc T)

variable {K K' : SmoothSSet.{0}} {T : Type}

/-- A map to a set takes the same value on an element and on its restrictions. -/
theorem constantSmooth_app_map (φ : K ⟶ constantSmooth T) {L L' : CartesianSpaceᵒᵖ} (a : L ⟶ L')
    {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (k : (K.obj L).obj n) :
    (φ.app L').app m ((K.obj L').map θ ((K.map a).app n k)) = (φ.app L).app n k :=
  (app_map (φ.app L') θ _).trans (congrArg (fun ψ : K.obj L ⟶ disc T => ψ.app n k) (φ.naturality a))

/-- In the affine charts the two vertices `∆̄^0 → ∆̄^1` are the points `0` and `1` of the line. -/
theorem cartesianMap_vertex (i : Fin 2) (x : (ExtendedSimplex.cartesianSpace 0).carrier) :
    ((ExtendedSimplex.cartesianMap fun _ : Fin 1 => i).1 x).1 0 = (i : ℕ) := by
  have h : ((ExtendedSimplex.chart 0).symm x.1).1 0 = 1 := by
    change (1 : ℝ) - ∑ i : Fin 0, _ = 1
    simp
  change FunOnFinite.linearMap ℝ ℝ (fun _ : Fin 1 => i) ((ExtendedSimplex.chart 0).symm x.1).1 1 = _
  fin_cases i <;> simp [FunOnFinite.linearMap_apply_apply, h]

/-- The map from a cartesian space to the point. -/
def toOrigin (L : CartesianSpace) : L ⟶ ExtendedSimplex.cartesianSpace 0 :=
  ⟨fun _ => ⟨0, trivial⟩, contMDiff_const⟩

/-- There is only one map to the point. -/
theorem eq_toOrigin {L : CartesianSpace} (f : L ⟶ ExtendedSimplex.cartesianSpace 0) :
    f = toOrigin L :=
  ContMDiffMap.ext fun _ => Subtype.ext (Subsingleton.elim _ _)

/-- Any two points of a cartesian space are the ends of a smooth path. -/
theorem exists_path (L : CartesianSpace) (p q : ExtendedSimplex.cartesianSpace 0 ⟶ L) :
    ∃ c : ExtendedSimplex.cartesianSpace 1 ⟶ L,
      (ExtendedSimplex.cartesianMap fun _ : Fin 1 => (0 : Fin 2)) ≫ c = p ∧
      (ExtendedSimplex.cartesianMap fun _ : Fin 1 => (1 : Fin 2)) ≫ c = q := by
  obtain ⟨e⟩ := L.diffeomorphic
  let o : (ExtendedSimplex.cartesianSpace 0).carrier := ⟨0, trivial⟩
  let x := e (p o)
  let y := e (q o)
  have hc : ContDiff ℝ ∞ fun t : EuclideanSpace ℝ (Fin 1) => x + t 0 • (y - x) := by fun_prop
  let c : ExtendedSimplex.cartesianSpace 1 ⟶ L :=
    ⟨fun t => e.symm (x + t.1 0 • (y - x)),
      e.symm.contMDiff.comp (hc.contMDiff.comp contMDiff_subtype_val)⟩
  have ho (z : (ExtendedSimplex.cartesianSpace 0).carrier) : z = o :=
    Subtype.ext (Subsingleton.elim _ _)
  refine ⟨c, ContMDiffMap.ext fun z => ?_, ContMDiffMap.ext fun z => ?_⟩
  · have h := cartesianMap_vertex 0 z
    change e.symm (x + ((ExtendedSimplex.cartesianMap fun _ : Fin 1 => (0 : Fin 2)).1 z).1 0 •
      (y - x)) = p z
    rw [h, ho z]
    simp [x]
  · have h := cartesianMap_vertex 1 z
    change e.symm (x + ((ExtendedSimplex.cartesianMap fun _ : Fin 1 => (1 : Fin 2)).1 z).1 0 •
      (y - x)) = q z
    rw [h, ho z]
    simp [y]

/-- The function on the smooth singular complex that a map to a set is. -/
def diagonal (φ : K ⟶ constantSmooth T) : SmoothSSet.singular.obj K ⟶ disc T where
  app n := (φ.app (op (ExtendedSimplex.cartesianSpace n.unop.len))).app n
  naturality _ _ θ := by
    ext k
    exact constantSmooth_app_map φ (ExtendedSimplex.cosimplicial.op.map θ) θ k

/-- The restriction of an element to a point of the cartesian space and a vertex of the simplex. -/
def vertexAt {L : CartesianSpace} {n : SimplexCategory} (p : ExtendedSimplex.cartesianSpace 0 ⟶ L)
    (v : ⦋0⦌ ⟶ n) (k : (K.obj (op L)).obj (op n)) : (SmoothSSet.singular.obj K) _⦋0⦌ :=
  (K.obj _).map v.op ((K.map p.op).app _ k)

/-- A map to a set is determined by its function on the smooth singular complex. -/
theorem diagonal_vertexAt (φ : K ⟶ constantSmooth T) {L : CartesianSpace} {n : SimplexCategory}
    (p : ExtendedSimplex.cartesianSpace 0 ⟶ L) (v : ⦋0⦌ ⟶ n) (k : (K.obj (op L)).obj (op n)) :
    (diagonal φ).app _ (vertexAt p v k) = (φ.app (op L)).app (op n) k :=
  constantSmooth_app_map φ p.op v.op k

/-- A function on the smooth singular complex takes the same value at all points and vertices of an
element. -/
theorem app_vertexAt_eq (ψ : SmoothSSet.singular.obj K ⟶ disc T) {L : CartesianSpace}
    {n : SimplexCategory} (p q : ExtendedSimplex.cartesianSpace 0 ⟶ L) (v w : ⦋0⦌ ⟶ n)
    (k : (K.obj (op L)).obj (op n)) :
    ψ.app _ (vertexAt p v k) = ψ.app _ (vertexAt q w k) := by
  wlog h : v.toOrderHom 0 ≤ w.toOrderHom 0 generalizing p q v w
  · exact (this q p w v (le_of_not_ge h)).symm
  obtain ⟨c, rfl, rfl⟩ := exists_path L p q
  let e : ⦋1⦌ ⟶ n := SimplexCategory.mkOfLe (n := n.len) _ _ h
  let x : (SmoothSSet.singular.obj K) _⦋1⦌ := (K.obj _).map e.op ((K.map c.op).app _ k)
  have hx (i : Fin 2) (u : ⦋0⦌ ⟶ n) (hu : SimplexCategory.const ⦋0⦌ ⦋1⦌ i ≫ e = u) :
      vertexAt ((ExtendedSimplex.cartesianMap fun _ : Fin 1 => i) ≫ c) u k =
        (SmoothSSet.singular.obj K).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op x := by
    subst hu
    let f := ExtendedSimplex.cartesianMap fun _ : Fin 1 => i
    change (K.obj _).map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ i ≫ e).op) ((K.map (f ≫ c).op).app _ k) =
      (K.obj _).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op
        ((K.map f.op).app _ ((K.obj _).map e.op ((K.map c.op).app _ k)))
    rw [NatTrans.naturality_apply, op_comp, op_comp, K.map_comp, Functor.map_comp_apply]
    rfl
  have h0 : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫ e = v := by
    ext i
    rw [Subsingleton.elim (α := Fin 1) i 0]
    rfl
  have h1 : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 ≫ e = w := by
    ext i
    rw [Subsingleton.elim (α := Fin 1) i 0]
    rfl
  rw [hx 0 v h0, hx 1 w h1, app_map, app_map]

/-- A point of a cartesian space. -/
def pointOf (L : CartesianSpace) : ExtendedSimplex.cartesianSpace 0 ⟶ L :=
  ⟨fun _ => (Classical.choice L.diffeomorphic).symm 0, contMDiff_const⟩

/-- The map to a set that a function on the smooth singular complex is. -/
def ofDiagonal (ψ : SmoothSSet.singular.obj K ⟶ disc T) : K ⟶ constantSmooth T where
  app L :=
    { app n := ↾fun k => ψ.app (op ⦋0⦌)
        (vertexAt (pointOf L.unop) (SimplexCategory.const ⦋0⦌ n.unop 0) k)
      naturality n m θ := by
        ext k
        refine Eq.trans (congrArg (ψ.app _) ?_) (app_vertexAt_eq ψ (pointOf L.unop) _
          (SimplexCategory.const ⦋0⦌ m.unop 0 ≫ θ.unop) _ k)
        change (K.obj _).map _ ((K.map _).app _ ((K.obj _).map θ k)) =
          (K.obj _).map _ ((K.map _).app _ k)
        rw [NatTrans.naturality_apply, ← Functor.map_comp_apply]
        rfl }
  naturality L L' a := by
    ext n k
    refine Eq.trans (congrArg (ψ.app _) ?_) (app_vertexAt_eq ψ (pointOf L'.unop ≫ a.unop) _
      (SimplexCategory.const ⦋0⦌ n.unop 0) _ k)
    change (K.obj _).map _ ((K.map _).app _ ((K.map _).app _ k)) =
      (K.obj _).map _ ((K.map (a ≫ (pointOf L'.unop).op)).app _ k)
    rw [K.map_comp]
    rfl

/-- Weak equivalences of smooth simplicial sets induce bijections on the maps to a set. -/
theorem bijective_comp_constantSmooth {q : K ⟶ K'} (hq : SmoothSSet.weakEquivalences q)
    (T : Type) : Function.Bijective fun φ : K' ⟶ constantSmooth T => q ≫ φ := by
  refine ⟨fun φ φ' h => ?_, fun φ => ?_⟩
  · have h' : diagonal φ = diagonal φ' := eq_of_comp_eq hq (by
      ext n k
      exact congrArg (fun χ : K ⟶ constantSmooth T => (χ.app _).app n k) h)
    ext L n k
    let v := SimplexCategory.const ⦋0⦌ n.unop 0
    refine (diagonal_vertexAt φ (pointOf L.unop) v k).symm.trans
      (Eq.trans ?_ (diagonal_vertexAt φ' (pointOf L.unop) v k))
    rw [h']
  · obtain ⟨ψ, hψ⟩ := exists_comp_eq hq (diagonal φ)
    refine ⟨ofDiagonal ψ, ?_⟩
    ext L n k
    refine Eq.trans ?_
      (diagonal_vertexAt φ (pointOf L.unop) (SimplexCategory.const ⦋0⦌ n.unop 0) k)
    rw [← hψ]
    change ψ.app _ (vertexAt _ _ ((q.app L).app n k)) =
      ψ.app _ ((q.app _).app _ (vertexAt _ _ k))
    refine congrArg (ψ.app _) ?_
    change (K'.obj _).map _ ((K'.map _).app _ ((q.app L).app n k)) =
      (q.app _).app _ ((K.obj _).map _ ((K.map _).app _ k))
    rw [NatTrans.naturality_apply]
    refine congrArg ((K'.obj _).map _) ?_
    exact congrArg (fun χ : K.obj L ⟶ K'.obj _ => χ.app n k) (q.naturality _).symm

end ComplementaryLemmas
