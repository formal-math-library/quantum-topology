import Canon.HigherCat.Pointed
import Canon.HigherCat.NFold
import Canon.HigherCat.Cell.Sanity
import Canon.Lemmas.HigherCat.BarSpace
import Canon.Lemmas.HigherCat.CoherentDiscrete
import Canon.Lemmas.HigherCat.GlobularYoneda
import Canon.Lemmas.HigherCat.MonoidNerve
import Canon.Lemmas.HigherCat.PointedPair
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.CodiscreteCategory
import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes

/-!
# Tests for pointed mapping spaces and spaces of k-endomorphisms
-/

namespace HigherCat

namespace PointedSanity

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

variable {N : ℕ}

/-- A constant map of simplicial sets takes every vertex to the given vertex. -/
theorem const_app_vertex {X Y : SSet.{u}} (y : Y _⦋0⦌) (a : X _⦋0⦌) :
    (SSet.const y : X ⟶ Y).app (op ⦋0⦌) a = y := by
  have h1 : ((⦋0⦌ : SimplexCategory).const ⦋0⦌ 0) = 𝟙 _ :=
    SimplexCategory.isTerminalZero.hom_ext _ _
  change Y.map ((⦋0⦌ : SimplexCategory).const ⦋0⦌ 0).op y = y
  rw [h1]
  simp

/-- The constant map at `x` takes every vertex at a multi-index `d` to the degenerate image of
`x`. -/
theorem constAt_app_vertex (A : NUpleSimplicialSpace.{u} N) {C : NUpleSimplicialSpace.{u} N}
    (x : C.Obj) (d : (Fin N → SimplexCategory)ᵒᵖ) (a : (A.obj d) _⦋0⦌) :
    ((A.constAt x).app d).app (op ⦋0⦌) a = (C.map (toZero d.unop).op).app (op ⦋0⦌) x :=
  const_app_vertex _ a

/-- The constant map at `x` takes every object to `x`. -/
theorem constAt_app_obj (A : NUpleSimplicialSpace.{u} N) {C : NUpleSimplicialSpace.{u} N}
    (x : C.Obj) (a : A.Obj) :
    ((A.constAt x).app (op (zeroIndex N))).app (op ⦋0⦌) a = x := by
  have h : toZero (zeroIndex N) = 𝟙 (zeroIndex N) := funext fun _ => Subsingleton.elim _ _
  rw [constAt_app_vertex]
  change (C.map (toZero (zeroIndex N)).op).app (op ⦋0⦌) x = x
  rw [h]
  simp

/-- A map that is constant at `x` on `A₀` is a point of the space of pointed maps: there is a
point whose underlying transformation is the vertex of the map. -/
theorem exists_point_of_strict {A₀ A : NUpleSimplicialSpace.{u} N} (j : A₀ ⟶ A)
    {C : NUpleSimplicialSpace.{u} N} (x : C.Obj) (f : A ⟶ C) (hf : j ≫ f = A₀.constAt x) :
    ∃ v : Δ[0] ⟶ pointedMapSpace j C x,
      v ≫ pointedMapSpace.forget j C x = SSet.const (coherentNat.ofNatTrans f) := by
  refine ⟨hoPullback.lift (a := SSet.const (coherentNat.ofNatTrans f)) (b := 𝟙 Δ[0]) ?_, ?_⟩
  · rw [SSet.const_comp, coherentNat.precomp_ofNatTrans, hf, Category.id_comp]
  · exact hoPullback.lift_fst _

/-- The constant map at `x` is a pointed map, so the space of pointed maps is never empty. -/
theorem exists_point_constAt {A₀ A : NUpleSimplicialSpace.{u} N} (j : A₀ ⟶ A)
    {C : NUpleSimplicialSpace.{u} N} (x : C.Obj) :
    ∃ v : Δ[0] ⟶ pointedMapSpace j C x,
      v ≫ pointedMapSpace.forget j C x = SSet.const (coherentNat.ofNatTrans (A.constAt x)) :=
  exists_point_of_strict j x _ (NUpleSimplicialSpace.comp_constAt j x)

/-- A pointed map sends the base to `x`, up to a path: for a vertex `a` of `A₀` at a
multi-index `d`, evaluation of pointed maps at the image of `a` is joined to the constant map at
the degenerate image of `x` by a family of paths. -/
theorem exists_path_evalAt {A₀ A : NUpleSimplicialSpace.{u} N} (j : A₀ ⟶ A)
    (C : NUpleSimplicialSpace.{u} N) (x : C.Obj) (d : (Fin N → SimplexCategory)ᵒᵖ)
    (a : (A₀.obj d) _⦋0⦌) :
    ∃ p : pointedMapSpace j C x ⟶ pathSpace (C.obj d),
      p ≫ pathSpace.ev _ 0 =
          pointedMapSpace.forget j C x ≫ coherentNat.evalAt d ((j.app d).app (op ⦋0⦌) a) ∧
        p ≫ pathSpace.ev _ 1 = SSet.const ((C.map (toZero d.unop).op).app (op ⦋0⦌) x) := by
  refine ⟨hoPullback.path _ _ ≫ (ihom Δ[1]).map (coherentNat.evalAt d a), ?_, ?_⟩
  · rw [Category.assoc, pathSpace.map_ev, ← hoPullback.condition₀_assoc,
      coherentNat.precomp_evalAt]
    rfl
  · rw [Category.assoc, pathSpace.map_ev, ← hoPullback.condition₁_assoc, SSet.const_comp,
      coherentNat.evalAt_ofNatTrans, SSet.comp_const, constAt_app_vertex]

/-- In a target whose level `d` has only constant paths, a pointed map takes every vertex of
the base at the level `d` to the degenerate image of `x`, on the nose. -/
theorem forget_evalAt_of_hasConstantPaths {A₀ A : NUpleSimplicialSpace.{u} N} (j : A₀ ⟶ A)
    (C : NUpleSimplicialSpace.{u} N) (x : C.Obj) (d : (Fin N → SimplexCategory)ᵒᵖ)
    (hC : HasConstantPaths (C.obj d)) (a : (A₀.obj d) _⦋0⦌) :
    pointedMapSpace.forget j C x ≫ coherentNat.evalAt d ((j.app d).app (op ⦋0⦌) a) =
      SSet.const ((C.map (toZero d.unop).op).app (op ⦋0⦌) x) := by
  obtain ⟨p, hp₀, hp₁⟩ := exists_path_evalAt j C x d a
  exact hp₀.symm.trans ((congrArg (fun e => p ≫ e) (hC.ev_eq 0 1)).trans hp₁)

/-- In a target whose space of objects has only constant paths, a constant map at an object
other than `x` is not a pointed map, as soon as the base `A₀` has an object. -/
theorem not_exists_point_constAt_of_ne {A₀ A : NUpleSimplicialSpace.{u} N} (j : A₀ ⟶ A)
    (C : NUpleSimplicialSpace.{u} N) (hC : HasConstantPaths (C.obj (op (zeroIndex N))))
    (a : A₀.Obj) (x y : C.Obj) (hxy : y ≠ x) :
    ¬ ∃ v : Δ[0] ⟶ pointedMapSpace j C x,
      v ≫ pointedMapSpace.forget j C x = SSet.const (coherentNat.ofNatTrans (A.constAt y)) := by
  rintro ⟨v, hv⟩
  have h := congrArg (fun t => v ≫ t)
    (forget_evalAt_of_hasConstantPaths j C x (op (zeroIndex N)) hC a)
  simp only [] at h
  rw [← Category.assoc, hv, SSet.const_comp, coherentNat.evalAt_ofNatTrans, SSet.comp_const,
    constAt_app_vertex] at h
  have h' := congrArg (fun t => t.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)) h
  simp only [const_app_vertex] at h'
  have hz : toZero (zeroIndex N) = 𝟙 (zeroIndex N) := funext fun _ => Subsingleton.elim _ _
  rw [hz] at h'
  simp only [op_id, CategoryTheory.Functor.map_id] at h'
  exact hxy h'

/-- Any map of multi-indices composed with the map to the zero multi-index is the map to the
zero multi-index. -/
theorem toZero_op_comp {d d' : (Fin N → SimplexCategory)ᵒᵖ} (g : d ⟶ d') :
    (toZero d.unop).op ≫ g = (toZero d'.unop).op :=
  Quiver.Hom.unop_inj (funext fun _ => Subsingleton.elim _ _)

/-- The family of constant maps from `A` to `C` at a family `h` of objects of `C` with parameters
in `K`: on every chain it forgets the point of `A` and the simplex coordinate and applies `h`
followed by the degeneracy to the last level of the chain. -/
def constFamily (A : NUpleSimplicialSpace.{u} N) {C : NUpleSimplicialSpace.{u} N} {K : SSet.{u}}
    (h : K ⟶ C.obj (op (zeroIndex N))) : CoherentFamily A C K :=
  fun n σ => snd (A.obj σ.left) (Δ[n] ⊗ K) ≫ snd Δ[n] K ≫ h ≫ C.map (toZero σ.right.unop).op

set_option backward.isDefEq.respectTransparency false in
/-- The family of constant maps at a family of objects is coherent. -/
theorem constFamily_isCoherent (A : NUpleSimplicialSpace.{u} N) {C : NUpleSimplicialSpace.{u} N}
    {K : SSet.{u}} (h : K ⟶ C.obj (op (zeroIndex N))) : (constFamily A h).IsCoherent := by
  intro k n θ σ
  simp only [constFamily, Category.assoc]
  erw [whiskerRight_snd_assoc, whiskerLeft_snd_assoc, whiskerRight_snd_assoc]
  rw [← C.map_comp, toZero_op_comp]
  rfl

/-- Reparametrising the family of constant maps reparametrises the family of objects. -/
theorem constFamily_comap (A : NUpleSimplicialSpace.{u} N) {C : NUpleSimplicialSpace.{u} N}
    {K K' : SSet.{u}} (κ : K' ⟶ K) (h : K ⟶ C.obj (op (zeroIndex N))) :
    (constFamily A h).comap κ = constFamily A (κ ≫ h) := by
  funext n σ
  simp only [constFamily, CoherentFamily.comap, Category.assoc]
  erw [whiskerLeft_snd_assoc, whiskerLeft_snd_assoc]

/-- The family of constant maps at the constant family of objects at `x` is the family of the
constant map at `x`. -/
theorem constFamily_const (A : NUpleSimplicialSpace.{u} N) {C : NUpleSimplicialSpace.{u} N}
    (K : SSet.{u}) (x : C.Obj) :
    constFamily A (SSet.const x : K ⟶ _) = CoherentFamily.ofNatTrans (A.constAt x) K := by
  funext n σ
  simp only [constFamily, CoherentFamily.ofNatTrans, NUpleSimplicialSpace.constAt,
    SSet.comp_const, SSet.const_comp]

/-- The constant maps from `A` to `C`, as a map from the space of objects of `C` to the space of
homotopy coherent natural transformations from `A` to `C`. -/
def constAtMap (A C : NUpleSimplicialSpace.{u} N) :
    C.obj (op (zeroIndex N)) ⟶ coherentNat A C where
  app Δ := ↾fun s => ⟨constFamily A (SSet.yonedaEquiv.symm s), constFamily_isCoherent A _⟩
  naturality Δ Δ' f := by
    refine ConcreteCategory.hom_ext _ _ fun s => Subtype.ext ?_
    refine Eq.trans ?_ (constFamily_comap A _ _).symm
    exact congrArg (constFamily A) (SSet.yonedaEquiv_symm_naturality_left f.unop s).symm

/-- On vertices the map of constant maps takes an object `y` to the constant map at `y`. -/
theorem constAtMap_app_vertex (A : NUpleSimplicialSpace.{u} N) {C : NUpleSimplicialSpace.{u} N}
    (y : C.Obj) : (constAtMap A C).app (op ⦋0⦌) y = coherentNat.ofNatTrans (A.constAt y) := by
  refine Subtype.ext ?_
  change constFamily A (SSet.yonedaEquiv.symm y) = _
  rw [SSet.yonedaEquiv_symm_zero]
  exact constFamily_const A _ y

/-- A map that is constant at `x` on `A₀` only up to a path is a point of the space of pointed
maps: a map `f` together with a path `γ`, in the space of homotopy coherent natural
transformations from `A₀` to `C`, from the restriction of `f` along `j` to the constant map at
`x`, gives a point whose underlying transformation is `f`. -/
theorem exists_point_of_path {A₀ A : NUpleSimplicialSpace.{u} N} (j : A₀ ⟶ A)
    {C : NUpleSimplicialSpace.{u} N} (x : C.Obj) (f : A ⟶ C) (γ : Δ[1] ⟶ coherentNat A₀ C)
    (h₀ : intervalVertex 0 ≫ γ = SSet.const (coherentNat.ofNatTrans (j ≫ f)))
    (h₁ : intervalVertex 1 ≫ γ = SSet.const (coherentNat.ofNatTrans (A₀.constAt x))) :
    ∃ v : Δ[0] ⟶ pointedMapSpace j C x,
      v ≫ pointedMapSpace.forget j C x = SSet.const (coherentNat.ofNatTrans f) := by
  refine ⟨hoPullback.mk (SSet.const (coherentNat.ofNatTrans f)) (𝟙 Δ[0]) (pathSpace.ofHom γ)
    ?_ ?_, hoPullback.mk_fst _ _ _ _ _⟩
  · rw [pathSpace.ofHom_ev, SSet.const_comp, coherentNat.precomp_ofNatTrans]
    exact h₀.symm
  · rw [pathSpace.ofHom_ev, Category.id_comp]
    exact h₁.symm

/-- The fibre is a homotopy fibre, not a strict one: an object `y` that is joined to `x` by an
edge of the space of objects of `C` is as good as `x`. The constant map at `y` is then a pointed
map for the chosen object `x`, whether or not `y` is `x`. -/
theorem exists_point_constAt_of_edge {A₀ A : NUpleSimplicialSpace.{u} N} (j : A₀ ⟶ A)
    {C : NUpleSimplicialSpace.{u} N} {x y : C.Obj} (e : SSet.Edge y x) :
    ∃ v : Δ[0] ⟶ pointedMapSpace j C x,
      v ≫ pointedMapSpace.forget j C x = SSet.const (coherentNat.ofNatTrans (A.constAt y)) := by
  refine exists_point_of_path j x (A.constAt y) (SSet.yonedaEquiv.symm e.edge ≫ constAtMap A₀ C)
    ?_ ?_
  · rw [← Category.assoc, intervalVertex_zero_comp_edge, SSet.const_comp, constAtMap_app_vertex,
      NUpleSimplicialSpace.comp_constAt]
  · rw [← Category.assoc, intervalVertex_one_comp_edge, SSet.const_comp, constAtMap_app_vertex]

/-- A concrete instance with a path that is not constant: in the constant diagram at the
interval `Δ[1]`, pointed by its vertex `1`, the constant map at the vertex `0` from a point is a
pointed map, although the two vertices are different objects. The strict fibre of the
restriction map has no such point. -/
theorem exists_point_constAt_interval (N : ℕ) :
    ∃ v : Δ[0] ⟶ pointedMapSpace (𝟙 (NUpleSimplicialSpace.const N (Δ[0] : SSet.{u})))
        (NUpleSimplicialSpace.const N (Δ[1] : SSet.{u})) (SSet.stdSimplex.obj₀Equiv.symm 1),
      v ≫ pointedMapSpace.forget (𝟙 (NUpleSimplicialSpace.const N (Δ[0] : SSet.{u})))
          (NUpleSimplicialSpace.const N (Δ[1] : SSet.{u})) (SSet.stdSimplex.obj₀Equiv.symm 1) =
        SSet.const (coherentNat.ofNatTrans ((NUpleSimplicialSpace.const N (Δ[0] : SSet.{u})).constAt
          (C := NUpleSimplicialSpace.const N (Δ[1] : SSet.{u}))
          (SSet.stdSimplex.obj₀Equiv.symm 0))) := by
  obtain ⟨e⟩ := (stdSimplex_nonempty_edge_iff.{u} (n := 1) 0 1).2 (by decide)
  exact exists_point_constAt_of_edge _ e

/-- The underlying `k`-morphism of the point of a classifying map `representable.desc c` is `c`. -/
theorem toCell_of_desc (k : ℕ) (C : NUpleSimplicialSpace.{u} N) (x : C.Obj)
    (c : (C.obj (op (cellIndex N k))) _⦋0⦌) (v : Δ[0] ⟶ kEnd k C x)
    (hv : v ≫ pointedMapSpace.forget _ C x =
        SSet.const (coherentNat.ofNatTrans (representable.desc c))) :
    v ≫ kEnd.toCell k C x = SSet.const c := by
  have h1 : ((⦋0⦌ : SimplexCategory).const ⦋0⦌ 0) = 𝟙 _ :=
    SimplexCategory.isTerminalZero.hom_ext _ _
  have h2 : ((representable.desc c).app (op (cellIndex N k))).app (op ⦋0⦌)
      (ULift.up (𝟙 (cellIndex N k))) = c := by
    change (C.obj (op (cellIndex N k))).map ((⦋0⦌ : SimplexCategory).const ⦋0⦌ 0).op
      ((C.map (𝟙 (cellIndex N k)).op).app (op ⦋0⦌) c) = c
    rw [h1]
    simp
  refine ((Category.assoc _ _ _).symm.trans (congrArg (fun t => t ≫ coherentNat.evalAt
    (F := representable.{u} (cellIndex N k)) (op (cellIndex N k)) (ULift.up (𝟙 (cellIndex N k))))
        hv)).trans ?_
  rw [SSet.const_comp]
  exact congrArg SSet.const ((coherentNat.evalAt_ofNatTrans (representable.desc c) _ _).trans h2)

/-- A `k`-morphism `c` whose classifying map is constant at `x` on the boundary of the `k`-cell
is a `k`-endomorphism of `x`: some point of `kEnd k C x` has `c` as underlying `k`-morphism. -/
theorem exists_point_kEnd_of_boundary (k : ℕ) (C : NUpleSimplicialSpace.{u} N) (x : C.Obj)
    (c : (C.obj (op (cellIndex N k))) _⦋0⦌)
    (hc : representableBoundaryι.{u} (cellIndex N k) ≫ representable.desc c =
        (representableBoundary.{u} (cellIndex N k)).constAt x) :
    ∃ v : Δ[0] ⟶ kEnd k C x, v ≫ kEnd.toCell k C x = SSet.const c := by
  obtain ⟨v, hv⟩ := exists_point_of_strict _ x _ hc
  exact ⟨v, toCell_of_desc k C x c v hv⟩

/-- The classifying map of the degenerate image of an object `x` in the level
`(1, …, 1, 0, …, 0)`, the `k`-fold identity of `x`, is the constant map at `x`. -/
theorem desc_degenerate (k : ℕ) {C : NUpleSimplicialSpace.{u} N} (x : C.Obj) :
    representable.desc ((C.map (toZero (cellIndex N k)).op).app (op ⦋0⦌) x) =
        (representable.{u} (cellIndex N k)).constAt x := by
  ext m n f
  have h : toZero m.unop = f.down ≫ toZero (cellIndex N k) :=
    funext fun _ => Subsingleton.elim _ _
  change (C.obj m).map (n.unop.const ⦋0⦌ 0).op
      ((C.map f.down.op).app (op ⦋0⦌) ((C.map (toZero (cellIndex N k)).op).app (op ⦋0⦌) x)) =
    (C.obj m).map (n.unop.const ⦋0⦌ 0).op ((C.map (toZero m.unop).op).app (op ⦋0⦌) x)
  rw [h, op_comp, Functor.map_comp]
  rfl

/-- The `k`-fold identity of `x` is a `k`-endomorphism of `x`. -/
theorem exists_point_kEnd_id (k : ℕ) (C : NUpleSimplicialSpace.{u} N) (x : C.Obj) :
    ∃ v : Δ[0] ⟶ kEnd k C x,
      v ≫ kEnd.toCell k C x = SSet.const ((C.map (toZero (cellIndex N k)).op).app (op ⦋0⦌) x) :=
  exists_point_kEnd_of_boundary k C x _
    (by rw [desc_degenerate, NUpleSimplicialSpace.comp_constAt])

/-- The space of `k`-endomorphisms is a homotopy fibre as well: the `k`-fold identity of an
object `y` that is joined to `x` by an edge of the space of objects of `C` is a `k`-endomorphism
of `x`, with that edge as the path from its boundary to the identities of `x`. -/
theorem exists_point_kEnd_id_of_edge (k : ℕ) (C : NUpleSimplicialSpace.{u} N) {x y : C.Obj}
    (e : SSet.Edge y x) :
    ∃ v : Δ[0] ⟶ kEnd k C x,
      v ≫ kEnd.toCell k C x =
        SSet.const ((C.map (toZero (cellIndex N k)).op).app (op ⦋0⦌) y) := by
  obtain ⟨v, hv⟩ := exists_point_constAt_of_edge (representableBoundaryι.{u} (cellIndex N k)) e
  rw [← desc_degenerate] at hv
  exact ⟨v, toCell_of_desc k C x _ v hv⟩

/-- The boundary of the `0`-cell is empty, so any two maps out of it agree. -/
theorem cellBoundary_zero_hom_ext {C : NUpleSimplicialSpace.{u} N}
    (f g : representableBoundary.{u} (cellIndex N 0) ⟶ C) : f = g := by
  ext m n a
  obtain ⟨a, ha⟩ := a
  obtain ⟨i, hi, _⟩ := (mem_cubeBoundary_iff a).1 ha
  exact absurd hi (Nat.not_lt_zero _)

/-- Every object of `C` is a `0`-endomorphism of `x`, whatever `x` is: the space of
`0`-endomorphisms is the space of all objects. -/
theorem exists_point_kEnd_zero (C : NUpleSimplicialSpace.{u} N) (x : C.Obj)
    (y : (C.obj (op (cellIndex N 0))) _⦋0⦌) :
    ∃ v : Δ[0] ⟶ kEnd 0 C x, v ≫ kEnd.toCell 0 C x = SSet.const y :=
  exists_point_kEnd_of_boundary 0 C x y (cellBoundary_zero_hom_ext _ _)

/-- For `0 < k` and `0 < N` the boundary of the `k`-cell has a vertex at every multi-index. -/
theorem exists_vertex_cellBoundary (hN : 0 < N) {k : ℕ} (hk : 0 < k)
    (d : (Fin N → SimplexCategory)ᵒᵖ) : Nonempty (((representableBoundary.{u} (cellIndex N k)).obj
        d) _⦋0⦌) := by
  refine ⟨⟨ULift.up (fun i => (SimplexCategory.const (d.unop i) (cellIndex N k i) 0)),
    (mem_cubeBoundary_iff _).2 ⟨⟨0, hN⟩, hk, ?_⟩⟩⟩
  intro hs
  have h1 : (cellIndex N k ⟨0, hN⟩).len = 1 := by simp [cellIndex, hk]
  obtain ⟨a, ha⟩ := hs (Fin.last _)
  have h2 := congrArg Fin.val ha
  simp [h1] at h2

/-- In a target whose level `d` has only constant paths, every face of the underlying
`k`-morphism of a `k`-endomorphism of `x` along a multi-simplex of the boundary of the `k`-cell
at the level `d` is the degenerate image of `x`. -/
theorem toCell_comp_map_of_hasConstantPaths (k : ℕ) (C : NUpleSimplicialSpace.{u} N) (x : C.Obj)
    (d : (Fin N → SimplexCategory)ᵒᵖ) (hC : HasConstantPaths (C.obj d))
    (a : ((representableBoundary.{u} (cellIndex N k)).obj d) _⦋0⦌) :
    kEnd.toCell k C x ≫ C.map (((representableBoundaryι.{u} (cellIndex N k)).app d).app (op ⦋0⦌)
        a).down.op =
      SSet.const ((C.map (toZero d.unop).op).app (op ⦋0⦌) x) := by
  have h1 := coherentNat.evalAt_map (F := representable.{u} (cellIndex N k)) (G := C)
    (((representableBoundaryι.{u} (cellIndex N k)).app d).app (op ⦋0⦌) a).down.op hC (ULift.up (𝟙
        (cellIndex N k)))
  have h2 : ((representable.{u} (cellIndex N k)).map (((representableBoundaryι.{u} (cellIndex N
      k)).app d).app (op ⦋0⦌) a).down.op).app
      (op ⦋0⦌) (ULift.up (𝟙 (cellIndex N k))) =
          ((representableBoundaryι.{u} (cellIndex N k)).app d).app (op ⦋0⦌) a :=
    ULift.ext _ _ (Category.comp_id (obj := Fin N → SimplexCategory) (X := d.unop)
      (Y := cellIndex N k) _)
  rw [h2] at h1
  have h3 := forget_evalAt_of_hasConstantPaths (representableBoundaryι.{u} (cellIndex N k)) C x d
      hC a
  rw [h1] at h3
  exact (Category.assoc _ _ _).trans h3

/-- A concrete instance: in the constant diagram at the discrete simplicial set on the two
truth values, with `N = 1`, the value `false` is not a `1`-endomorphism of `true`. -/
theorem not_exists_point_kEnd_bool :
    ¬ ∃ v : Δ[0] ⟶ kEnd 1 (NUpleSimplicialSpace.const 1 (discrete.obj Bool)) true,
      v ≫ kEnd.toCell 1 (NUpleSimplicialSpace.const 1 (discrete.obj Bool)) true =
        SSet.const false := by
  rintro ⟨v, hv⟩
  obtain ⟨a⟩ := exists_vertex_cellBoundary.{0} Nat.one_pos Nat.one_pos (op (zeroIndex 1))
  have h := toCell_comp_map_of_hasConstantPaths 1
    (NUpleSimplicialSpace.const 1 (discrete.obj Bool)) true (op (zeroIndex 1))
    (hasConstantPaths_discrete _) a
  have h' : kEnd.toCell 1 (NUpleSimplicialSpace.const 1 (discrete.obj Bool)) true =
      SSet.const true := (Category.comp_id _).symm.trans h
  rw [h', SSet.comp_const] at hv
  have h'' := congrArg (fun t => t.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)) hv
  exact Bool.false_ne_true h''.symm

/-- In the same diagram `false` is a `0`-endomorphism of `true`: the space of `0`-endomorphisms
does not depend on the chosen object. -/
theorem exists_point_kEnd_zero_bool :
    ∃ v : Δ[0] ⟶ kEnd 0 (NUpleSimplicialSpace.const 1 (discrete.obj Bool)) true,
      v ≫ kEnd.toCell 0 (NUpleSimplicialSpace.const 1 (discrete.obj Bool)) true =
        SSet.const false :=
  exists_point_kEnd_zero _ _ _

/-- A constant map followed by a map `f` is the constant map at the image of the object
under `f`. -/
theorem constAt_comp (A' : NUpleSimplicialSpace.{u} N) {A C : NUpleSimplicialSpace.{u} N}
    (a : A.Obj) (f : A ⟶ C) :
    A'.constAt a ≫ f = A'.constAt ((f.app (op (zeroIndex N))).app (op ⦋0⦌) a) := by
  ext m : 2
  have h : (f.app m).app (op ⦋0⦌) ((A.map (toZero m.unop).op).app (op ⦋0⦌) a) =
      (C.map (toZero m.unop).op).app (op ⦋0⦌) ((f.app (op (zeroIndex N))).app (op ⦋0⦌) a) :=
    congrArg (fun t => t.app (op ⦋0⦌) a) (f.naturality (toZero m.unop).op)
  exact (SSet.const_comp _ _).trans (congrArg SSet.const h)

/-- The source's notion: when the base is a point, included in `A` as the object `a`, and the
space of objects of the target has only constant paths, a map `f` is a pointed map exactly when
it takes `a` to `x`. -/
theorem exists_point_iff_of_point {A C : NUpleSimplicialSpace.{u} N} (a : A.Obj) (x : C.Obj)
    (hC : HasConstantPaths (C.obj (op (zeroIndex N)))) (f : A ⟶ C) :
    (∃ v : Δ[0] ⟶ pointedMapSpace ((NUpleSimplicialSpace.const N Δ[0]).constAt a) C x,
      v ≫ pointedMapSpace.forget ((NUpleSimplicialSpace.const N Δ[0]).constAt a) C x =
        SSet.const (coherentNat.ofNatTrans f)) ↔
      (f.app (op (zeroIndex N))).app (op ⦋0⦌) a = x := by
  have hz : toZero (zeroIndex N) = 𝟙 (zeroIndex N) := funext fun _ => Subsingleton.elim _ _
  constructor
  · rintro ⟨v, hv⟩
    have h := congrArg (fun t => v ≫ t)
      (forget_evalAt_of_hasConstantPaths ((NUpleSimplicialSpace.const N Δ[0]).constAt a) C x
        (op (zeroIndex N)) hC (SSet.stdSimplex.obj₀Equiv.symm 0))
    simp only [] at h
    rw [← Category.assoc, hv, SSet.const_comp, coherentNat.evalAt_ofNatTrans, SSet.comp_const,
      constAt_app_vertex] at h
    have h' := congrArg (fun t => t.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)) h
    simp only [const_app_vertex] at h'
    rw [hz] at h'
    simp only [op_id, CategoryTheory.Functor.map_id] at h'
    exact h'
  · intro h
    exact exists_point_of_strict _ x f (by rw [constAt_comp, h])

/-- The nerve of a small category as a `1`-uple simplicial space with discrete levels: its
level `(k)` is the discrete simplicial set on the set of chains of `k` composable morphisms. -/
def nerveSpace (𝒞 : Type) [SmallCategory 𝒞] : NUpleSimplicialSpace.{0} 1 :=
  (Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op ⋙ nerve 𝒞 ⋙ SimplicialObject.const Type

/-- The object of the nerve given by an object of the category. -/
def nerveObj {𝒞 : Type} [SmallCategory 𝒞] (x : 𝒞) : (nerveSpace 𝒞).Obj :=
  ComposableArrows.mk₀ x

/-- The `1`-morphism of the nerve given by a morphism of the category. -/
def nerveHom {𝒞 : Type} [SmallCategory 𝒞] {a b : 𝒞} (f : a ⟶ b) :
    ((nerveSpace 𝒞).obj (op (cellIndex 1 1))) _⦋0⦌ :=
  ComposableArrows.mk₁ f

/-- A monotone map to a two-element ordinal that is not surjective is constant. -/
theorem exists_eq_const_of_not_surjective {X Y : SimplexCategory} (hY : Y.len = 1) (h : X ⟶ Y)
    (hs : ¬ Function.Surjective h.toOrderHom) :
    ∃ j : Fin (Y.len + 1), h = X.const ⦋0⦌ 0 ≫ SimplexCategory.const ⦋0⦌ Y j := by
  have hy : ∃ y, ∀ t, h.toOrderHom t ≠ y := by
    by_contra hc
    exact hs fun y => by
      by_contra hy
      exact hc ⟨y, fun t ht => hy ⟨t, ht⟩⟩
  obtain ⟨y, hy⟩ := hy
  refine ⟨h.toOrderHom 0, ?_⟩
  ext t : 3
  have h1 := hy t
  have h2 := hy 0
  have h3 := (h.toOrderHom t).2
  have h4 := (h.toOrderHom 0).2
  have h5 := y.2
  have h1' : (h.toOrderHom t : ℕ) ≠ y := fun e => h1 (Fin.ext e)
  have h2' : (h.toOrderHom 0 : ℕ) ≠ y := fun e => h2 (Fin.ext e)
  refine Fin.ext ?_
  change (h.toOrderHom t : ℕ) = (h.toOrderHom 0 : ℕ)
  omega

/-- In the nerve of a small category the `1`-endomorphisms of an object `x` are the morphisms
from `x` to `x`: a morphism `f` from `a` to `b` underlies a point of the space of
`1`-endomorphisms of `x` exactly when `a` and `b` are both `x`. -/
theorem exists_point_kEnd_nerve_iff (𝒞 : Type) [SmallCategory 𝒞] (x : 𝒞) {a b : 𝒞} (f : a ⟶ b) :
    (∃ v : Δ[0] ⟶ kEnd 1 (nerveSpace 𝒞) (nerveObj x),
      v ≫ kEnd.toCell 1 (nerveSpace 𝒞) (nerveObj x) = SSet.const (nerveHom f)) ↔
      a = x ∧ b = x := by
  have hC : ∀ d, HasConstantPaths ((nerveSpace 𝒞).obj d) := fun d => hasConstantPaths_discrete _
  have hlen : (cellIndex 1 1 (0 : Fin 1)).len = 1 := by simp [cellIndex]
  constructor
  · rintro ⟨v, hv⟩
    have key : ∀ s : ((representableBoundary.{0} (cellIndex 1 1)).obj (op (zeroIndex 1))) _⦋0⦌,
        ((nerveSpace 𝒞).map (((representableBoundaryι.{0} (cellIndex 1 1)).app (op (zeroIndex
            1))).app (op ⦋0⦌)
          s).down.op).app (op ⦋0⦌) (nerveHom f) =
        ((nerveSpace 𝒞).map (toZero (zeroIndex 1)).op).app (op ⦋0⦌) (nerveObj x) := by
      intro s
      have h := toCell_comp_map_of_hasConstantPaths 1 (nerveSpace 𝒞) (nerveObj x)
        (op (zeroIndex 1)) (hC _) s
      have h2 := congrArg (fun t => v ≫ t) h
      simp only [] at h2
      rw [← Category.assoc, hv, SSet.const_comp, SSet.comp_const] at h2
      have h3 := congrArg (fun t => t.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)) h2
      simp only [const_app_vertex] at h3
      exact h3
    constructor
    · have h := key ⟨ULift.up (fun i => SimplexCategory.const ⦋0⦌ (cellIndex 1 1 i) 0),
        (mem_cubeBoundary_iff _).2 ⟨0, Nat.one_pos, fun hs => by
          obtain ⟨t, ht⟩ := hs (Fin.last _)
          have h2 := congrArg Fin.val ht
          simp [hlen] at h2⟩⟩
      exact congrArg (fun t : ComposableArrows 𝒞 0 => t.obj 0) h
    · have h := key ⟨ULift.up (fun i => SimplexCategory.const ⦋0⦌ (cellIndex 1 1 i) (Fin.last _)),
        (mem_cubeBoundary_iff _).2 ⟨0, Nat.one_pos, fun hs => by
          obtain ⟨t, ht⟩ := hs 0
          have h2 := congrArg Fin.val ht
          simp [hlen] at h2⟩⟩
      exact congrArg (fun t : ComposableArrows 𝒞 0 => t.obj 0) h
  · rintro ⟨rfl, rfl⟩
    refine exists_point_kEnd_of_boundary 1 (nerveSpace 𝒞) (nerveObj b) (nerveHom f) ?_
    ext m l s
    obtain ⟨g, hg'⟩ := s
    obtain ⟨i, hi, hg⟩ := (mem_cubeBoundary_iff g).1 hg'
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain ⟨j, hj⟩ := exists_eq_const_of_not_surjective hlen (g.down 0) hg
    have h1 : (nerve 𝒞).map (SimplexCategory.const ⦋0⦌ (cellIndex 1 1 0) j).op
        (ComposableArrows.mk₁ f) = ComposableArrows.mk₀ b := by
      have hall : ∀ j' : Fin 2, (ComposableArrows.mk₁ f).obj j' = b := by
        intro j'
        fin_cases j' <;> rfl
      exact ComposableArrows.ext₀ (hall j)
    change (nerve 𝒞).map (g.down 0).op (ComposableArrows.mk₁ f) =
      (nerve 𝒞).map ((m.unop 0).const ⦋0⦌ 0).op (ComposableArrows.mk₀ b)
    rw [hj, op_comp, Functor.map_comp]
    exact congrArg ((nerve 𝒞).map ((m.unop 0).const ⦋0⦌ 0).op) h1

/-- The map of nerves induced by a functor. -/
def nerveSpaceMap {𝒜 𝒞 : Type} [SmallCategory 𝒜] [SmallCategory 𝒞] (F : 𝒜 ⥤ 𝒞) :
    nerveSpace 𝒜 ⟶ nerveSpace 𝒞 :=
  Functor.whiskerLeft _ (Functor.whiskerRight (nerveMap F) _)

/-- Between the nerves of small categories with chosen objects `a` and `x`, the map induced by
a functor `F` is a pointed map exactly when `F` takes `a` to `x`. -/
theorem exists_point_nerve_iff {𝒜 𝒞 : Type} [SmallCategory 𝒜] [SmallCategory 𝒞] (a : 𝒜)
    (x : 𝒞) (F : 𝒜 ⥤ 𝒞) :
    (∃ v : Δ[0] ⟶ pointedMapSpace ((NUpleSimplicialSpace.const 1 Δ[0]).constAt (nerveObj a))
        (nerveSpace 𝒞) (nerveObj x),
      v ≫ pointedMapSpace.forget ((NUpleSimplicialSpace.const 1 Δ[0]).constAt (nerveObj a))
          (nerveSpace 𝒞) (nerveObj x) =
        SSet.const (coherentNat.ofNatTrans (nerveSpaceMap F))) ↔ F.obj a = x := by
  rw [exists_point_iff_of_point (nerveObj a) (nerveObj x) (hasConstantPaths_discrete _)
    (nerveSpaceMap F)]
  have h1 : ((nerveSpaceMap F).app (op (zeroIndex 1))).app (op ⦋0⦌) (nerveObj a) =
      nerveObj (F.obj a) := ComposableArrows.ext₀ rfl
  rw [h1]
  exact ⟨fun h => congrArg (fun t : ComposableArrows 𝒞 0 => t.obj 0) h, fun h => by rw [h]⟩

/-- Any two maps into the simplicial set of homotopy coherent natural transformations out of
the boundary of the `0`-cell agree, because this boundary is empty. -/
theorem coherentNat_cellBoundary_zero_hom_ext {C : NUpleSimplicialSpace.{u} N} {K : SSet.{u}}
    (φ ψ : K ⟶ coherentNat (representableBoundary.{u} (cellIndex N 0)) C) : φ = ψ := by
  ext Δ x
  refine Subtype.ext ?_
  funext n σ
  ext m ⟨p, _⟩
  obtain ⟨p, hp⟩ := p
  obtain ⟨i, hi, _⟩ := (mem_cubeBoundary_iff p).1 hp
  exact absurd hi (Nat.not_lt_zero _)

/-- The space of `0`-endomorphisms of `x` is the space of objects of `C`, whatever `x` is: the
map from it to the level `(0, …, 0)` of `C` is a weak homotopy equivalence. -/
theorem isWeakEquivalence_toCell_zero (C : NUpleSimplicialSpace.{u} N) (x : C.Obj) :
    IsWeakEquivalence (kEnd.toCell 0 C x) := by
  have hB : HasConstantPaths (coherentNat (representableBoundary.{u} (cellIndex N 0)) C) :=
    fun K Φ => coherentNat_cellBoundary_zero_hom_ext _ _
  let f := coherentNat.precomp (representableBoundaryι.{u} (cellIndex N 0)) C
  let g : Δ[0] ⟶ coherentNat (representableBoundary.{u} (cellIndex N 0)) C :=
    SSet.const (coherentNat.ofNatTrans ((representableBoundary.{u} (cellIndex N 0)).constAt x))
  have w : 𝟙 (coherentNat (representable.{u} (cellIndex N 0)) C) ≫ f =
      SSet.stdSimplex.isTerminalObj₀.from (coherentNat (representable.{u} (cellIndex N 0)) C) ≫ g :=
    coherentNat_cellBoundary_zero_hom_ext _ _
  have hiso : IsIso (Limits.pullback.lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _) w) := by
    refine ⟨Limits.pullback.fst f g, Limits.pullback.lift_fst _ _ _, ?_⟩
    apply Limits.pullback.hom_ext
    · rw [Category.assoc, Limits.pullback.lift_fst, Category.comp_id, Category.id_comp]
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have h1 : IsWeakEquivalence (hoPullback.lift w) :=
    (hB.isWeakEquivalence_hoPullback_lift_iff f g w).2 (isWeakEquivalence_of_isIso _)
  have h2 : IsWeakEquivalence (pointedMapSpace.forget (representableBoundaryι.{u} (cellIndex N 0))
      C x) := by
    refine IsWeakEquivalence.of_comp_left h1 ?_
    have e : hoPullback.lift w ≫ pointedMapSpace.forget (representableBoundaryι.{u} (cellIndex N
        0)) C x = 𝟙 _ :=
      hoPullback.lift_fst w
    rw [e]
    exact isWeakEquivalence_id _
  exact h2.comp (CellSanity.isWeakEquivalence_evalAt_representable (cellIndex N 0) C)

/-- Outside the range `k ≤ N` the space of `k`-endomorphisms of an object of an `N`-uple
simplicial space is the space of its `N`-endomorphisms: the `k`-cell and its boundary are then
the `N`-cell and its boundary. -/
theorem kEnd_eq_kEnd_self_of_le {k : ℕ} (h : N ≤ k) (C : NUpleSimplicialSpace.{u} N)
    (x : C.Obj) : kEnd k C x = kEnd N C x := by
  have hi : cellIndex N k = cellIndex N N := by
    funext i
    have h1 : (i : ℕ) < k := lt_of_lt_of_le i.isLt h
    simp [cellIndex, h1]
  have key : ∀ (c c' : Fin N → SimplexCategory) (_ : c = c')
      (A : Subfunctor (((yoneda.obj c ⋙ uliftFunctor.{u, 0}) ⋙ SimplicialObject.const (Type u)) ⋙
        (evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋0⦌)))
      (A' : Subfunctor (((yoneda.obj c' ⋙ uliftFunctor.{u, 0}) ⋙
        SimplicialObject.const (Type u)) ⋙ (evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋0⦌))),
      (∀ m, A.obj m = {f | ∃ (S : Fin N → SimplexCategory) (g : m.unop ⟶ S) (h : S ⟶ c),
        ∑ i, (S i).len < ∑ i, (c i).len ∧ ULift.down (α := m.unop ⟶ c) f = g ≫ h}) →
      (∀ m, A'.obj m = {f | ∃ (S : Fin N → SimplexCategory) (g : m.unop ⟶ S) (h : S ⟶ c'),
        ∑ i, (S i).len < ∑ i, (c' i).len ∧ ULift.down (α := m.unop ⟶ c') f = g ≫ h}) →
      pointedMapSpace (N := N) (A₀ := A.toFunctor ⋙ SimplicialObject.const (Type u))
          (A := (yoneda.obj c ⋙ uliftFunctor.{u, 0}) ⋙ SimplicialObject.const (Type u))
          (Functor.whiskerRight A.ι (SimplicialObject.const (Type u))) C x =
        pointedMapSpace (N := N) (A₀ := A'.toFunctor ⋙ SimplicialObject.const (Type u))
          (A := (yoneda.obj c' ⋙ uliftFunctor.{u, 0}) ⋙ SimplicialObject.const (Type u))
          (Functor.whiskerRight A'.ι (SimplicialObject.const (Type u))) C x := by
    intro c c' hc A A' hA hA'
    subst hc
    have hAA : A = A' := Subfunctor.ext (funext fun m => (hA m).trans (hA' m).symm)
    rw [hAA]
  exact key _ _ hi (representableBoundaryPresheaf.{u} (cellIndex N k))
      (representableBoundaryPresheaf.{u} (cellIndex N N))
    (fun _ => rfl) (fun _ => rfl)

/-- The classifying map of a `k`-morphism `c` takes a vertex of the cell, a morphism `f` of
multi-indices, to the image of `c` under the structure map along `f`. -/
theorem desc_app_vertex {k : ℕ} {C : NUpleSimplicialSpace.{u} N}
    (c : (C.obj (op (cellIndex N k))) _⦋0⦌) (m : (Fin N → SimplexCategory)ᵒᵖ)
    (f : ULift.{u} (m.unop ⟶ cellIndex N k)) :
    ((representable.desc c).app m).app (op ⦋0⦌) f = (C.map f.down.op).app (op ⦋0⦌) c := by
  have h1 : ((⦋0⦌ : SimplexCategory).const ⦋0⦌ 0) = 𝟙 _ :=
    SimplexCategory.isTerminalZero.hom_ext _ _
  change (C.obj m).map ((⦋0⦌ : SimplexCategory).const ⦋0⦌ 0).op
    ((C.map f.down.op).app (op ⦋0⦌) c) = _
  rw [h1]
  simp

/-- The source and target condition, on the nose: when every level of `C` has only constant
paths, a `k`-morphism `c` of `C` underlies a point of the space of `k`-endomorphisms of `x`
exactly when its classifying map is constant at `x` on the boundary of the `k`-cell. -/
theorem exists_point_kEnd_iff_boundary (k : ℕ) (C : NUpleSimplicialSpace.{u} N) (x : C.Obj)
    (hC : ∀ d, HasConstantPaths (C.obj d)) (c : (C.obj (op (cellIndex N k))) _⦋0⦌) :
    (∃ v : Δ[0] ⟶ kEnd k C x, v ≫ kEnd.toCell k C x = SSet.const c) ↔
      representableBoundaryι.{u} (cellIndex N k) ≫ representable.desc c =
          (representableBoundary.{u} (cellIndex N k)).constAt x := by
  refine ⟨?_, exists_point_kEnd_of_boundary k C x c⟩
  rintro ⟨v, hv⟩
  refine NUpleDiscrete.hom_ext (P := (representableBoundaryPresheaf.{u} (cellIndex N
      k)).toFunctor) fun m s => ?_
  have h := toCell_comp_map_of_hasConstantPaths k C x m (hC m) s
  have h2 := congrArg (fun t => v ≫ t) h
  simp only [] at h2
  rw [← Category.assoc, hv, SSet.const_comp, SSet.comp_const] at h2
  have h3 := congrArg (fun t => t.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)) h2
  simp only [const_app_vertex] at h3
  exact (desc_app_vertex c m _).trans
    (h3.trans (constAt_app_vertex (representableBoundary.{u} (cellIndex N k)) x m s).symm)

open CubeBoundary in
/-- The whole boundary of the cube counts, all `2 k` faces of it: when every level of `C` has
only constant paths, a `k`-morphism `c` of `C` underlies a point of the space of
`k`-endomorphisms of `x` exactly when, for every direction `i < k` and each of the two vertices
`δ` of the entry `i` of `(1, …, 1, 0, …, 0)`, the face of `c` at `δ` in the direction `i`, at the
multi-index with `⦋0⦌` at the place `i`, is the degenerate image of `x`. -/
theorem exists_point_kEnd_iff_faces (k : ℕ) (C : NUpleSimplicialSpace.{u} N) (x : C.Obj)
    (hC : ∀ d, HasConstantPaths (C.obj d)) (c : (C.obj (op (cellIndex N k))) _⦋0⦌) :
    (∃ v : Δ[0] ⟶ kEnd k C x, v ≫ kEnd.toCell k C x = SSet.const c) ↔
      ∀ (i : Fin N), (i : ℕ) < k → ∀ (δ : ℕ) (hδ : δ ≤ (cellIndex N k i).len),
        (C.map (faceHom (cellIndex N k) i δ hδ).op).app (op ⦋0⦌) c =
          (C.map (toZero (zeroAt (cellIndex N k) i)).op).app (op ⦋0⦌) x := by
  rw [exists_point_kEnd_iff_boundary k C x hC c]
  constructor
  · intro h i hi δ hδ
    let s : (representableBoundaryPresheaf.{u} (cellIndex N k)).obj (op (zeroAt (cellIndex N k)
        i)) :=
      ⟨ULift.up (faceHom (cellIndex N k) i δ hδ),
        mem_cubeBoundary_of_eq_zero hi (if_pos rfl) (𝟙 (zeroAt (cellIndex N k) i))
          (faceHom (cellIndex N k) i δ hδ) (Category.id_comp _).symm⟩
    have h1 := congrArg (fun t => (t.app (op (zeroAt (cellIndex N k) i))).app (op ⦋0⦌) s) h
    exact (desc_app_vertex c _ _).symm.trans
      (h1.trans (constAt_app_vertex (representableBoundary.{u} (cellIndex N k)) x _ s))
  · intro h
    refine NUpleDiscrete.hom_ext (P := (representableBoundaryPresheaf.{u} (cellIndex N
        k)).toFunctor) fun m s => ?_
    obtain ⟨i, hi, hs⟩ := (mem_cubeBoundary_iff s.1).1 s.2
    have hlen : (cellIndex N k i).len = 1 := cellIndex_len_of_lt hi
    have hδ : ((s.1.down i).toOrderHom 0 : ℕ) ≤ (cellIndex N k i).len :=
      Nat.le_of_lt_succ ((s.1.down i).toOrderHom 0).isLt
    have hfac := collapseHom_comp_faceHom s.1.down i _ hδ
      (fun t => val_eq_of_not_surjective hlen _ hs t)
    have e1 : (C.map s.1.down.op).app (op ⦋0⦌) c =
        (C.map (collapseHom s.1.down i).op).app (op ⦋0⦌)
          ((C.map (faceHom (cellIndex N k) i _ hδ).op).app (op ⦋0⦌) c) := by
      conv_lhs => rw [← hfac, op_comp, Functor.map_comp]
      rfl
    have e2 : (C.map (collapseHom s.1.down i).op).app (op ⦋0⦌)
          ((C.map (toZero (zeroAt (cellIndex N k) i)).op).app (op ⦋0⦌) x) =
        (C.map (toZero m.unop).op).app (op ⦋0⦌) x := by
      have h3 : toZero m.unop = collapseHom s.1.down i ≫ toZero (zeroAt (cellIndex N k) i) :=
        funext fun _ => Subsingleton.elim _ _
      rw [h3, op_comp, Functor.map_comp]
      rfl
    refine (desc_app_vertex c m _).trans
      (Eq.trans ?_ (constAt_app_vertex (representableBoundary.{u} (cellIndex N k)) x m s).symm)
    exact e1.trans ((congrArg _ (h i hi _ hδ)).trans e2)

/-- A simplicial operator applied to the degenerate image of a vertex gives the degenerate
image of the vertex. -/
theorem map_map_vertex (X : SSet.{u}) {A B : SimplexCategory} (f : A ⟶ B) (x : X _⦋0⦌) :
    X.map f.op (X.map (B.const ⦋0⦌ 0).op x) = X.map (A.const ⦋0⦌ 0).op x := by
  have h : A.const ⦋0⦌ 0 = f ≫ B.const ⦋0⦌ 0 := SimplexCategory.isTerminalZero.hom_ext _ _
  rw [h, op_comp, Functor.map_comp_apply]

/-- The external product of two simplicial sets `X` and `Y` as a `2`-uple simplicial space with
discrete levels: its level `(m₀, m₁)` is the discrete simplicial set on the set of pairs of an
`m₀`-simplex of `X` and an `m₁`-simplex of `Y`, and a morphism of double indices acts on the
first entry by its component in the direction `0` and on the second entry by its component in
the direction `1`. When `X` and `Y` are nerves of categories this is the double nerve of their
product double category: horizontal arrows are the arrows of the first category, vertical arrows
those of the second, and every pair of arrows is a square. -/
def externalProduct (X Y : SSet.{u}) : NUpleSimplicialSpace.{u} 2 :=
  FunctorToTypes.prod ((Pi.eval (fun _ : Fin 2 => SimplexCategory) 0).op ⋙ X)
    ((Pi.eval (fun _ : Fin 2 => SimplexCategory) 1).op ⋙ Y) ⋙ SimplicialObject.const (Type u)

/-- A structure map of the external product acts on a pair of simplices entry by entry. -/
theorem externalProduct_map_app (X Y : SSet.{u}) {m m' : Fin 2 → SimplexCategory} (f : m ⟶ m')
    (p : X.obj (op (m' 0)) × Y.obj (op (m' 1))) :
    ((externalProduct X Y).map f.op).app (op ⦋0⦌) p =
      (X.map (f 0).op p.1, Y.map (f 1).op p.2) :=
  rfl

/-- The levels of the external product have only constant paths. -/
theorem hasConstantPaths_externalProduct (X Y : SSet.{u}) (d : (Fin 2 → SimplexCategory)ᵒᵖ) :
    HasConstantPaths ((externalProduct X Y).obj d) :=
  hasConstantPaths_discrete _

open CubeBoundary in
/-- The case `k = 2` in a double category. In the external product of two simplicial sets `X`
and `Y`, with discrete levels, whose horizontal arrows are the edges of `X`, whose vertical
arrows are the edges of `Y` and whose squares are the pairs of an edge of `X` and an edge of `Y`,
the only `2`-endomorphism of an object `(x, y)` is the pair of the degenerate edges at `x` and at
`y`. So a pair of loops at `x` and at `y`, a square all of whose four corners are `(x, y)`, is
not enough, and neither is a pair one of whose two edges is degenerate, a square two of whose
four sides, the two in one direction, are identities. -/
theorem exists_point_kEnd_two_externalProduct_iff (X Y : SSet.{u}) (x : X _⦋0⦌) (y : Y _⦋0⦌)
    (a : X _⦋1⦌) (b : Y _⦋1⦌) :
    (∃ v : Δ[0] ⟶ kEnd 2 (externalProduct X Y) (x, y),
      v ≫ kEnd.toCell 2 (externalProduct X Y) (x, y) = SSet.const (a, b)) ↔
      a = X.σ 0 x ∧ b = Y.σ 0 y := by
  refine (exists_point_kEnd_iff_faces 2 (externalProduct X Y) (x, y)
    (hasConstantPaths_externalProduct X Y) (a, b)).trans ?_
  have hσ : (SimplexCategory.σ (0 : Fin 1) : ⦋1⦌ ⟶ ⦋0⦌) = (⦋1⦌ : SimplexCategory).const ⦋0⦌ 0 :=
    SimplexCategory.isTerminalZero.hom_ext _ _
  constructor
  · intro h
    have h1 := congrArg Prod.fst (h 1 (by decide) 0 (Nat.zero_le _))
    have h0 := congrArg Prod.snd (h 0 (by decide) 0 (Nat.zero_le _))
    refine ⟨?_, ?_⟩
    · change X.map (𝟙 ⦋1⦌).op a = X.map ((⦋1⦌ : SimplexCategory).const ⦋0⦌ 0).op x at h1
      rw [← hσ] at h1
      have h1' : a = X.map (SimplexCategory.σ (0 : Fin 1)).op x := by simpa using h1
      exact h1'
    · change Y.map (𝟙 ⦋1⦌).op b = Y.map ((⦋1⦌ : SimplexCategory).const ⦋0⦌ 0).op y at h0
      rw [← hσ] at h0
      have h0' : b = Y.map (SimplexCategory.σ (0 : Fin 1)).op y := by simpa using h0
      exact h0'
  · rintro ⟨rfl, rfl⟩ i _ δ hδ
    refine Prod.ext ?_ ?_
    · change X.map _ (X.map (SimplexCategory.σ (0 : Fin 1)).op x) = _
      rw [hσ]
      exact map_map_vertex X _ x
    · change Y.map _ (Y.map (SimplexCategory.σ (0 : Fin 1)).op y) = _
      rw [hσ]
      exact map_map_vertex Y _ y

/-- The non-examples for `k = 2`, in the double nerve of the product of two monoids `M` and `M'`,
which has one object: the square given by elements `g` of `M` and `g'` of `M'` is a
`2`-endomorphism of the object exactly when `g = 1` and `g' = 1`. All four corners of every
square are the object, and the square of `(1, g')` has identities as its two vertical sides. -/
theorem exists_point_kEnd_two_monoid_iff (M M' : Type) [Monoid M] [Monoid M'] (g : M) (g' : M')
    (x : (nerve (SingleObj M)) _⦋0⦌) (y : (nerve (SingleObj M')) _⦋0⦌) :
    (∃ v : Δ[0] ⟶ kEnd 2 (externalProduct (nerve (SingleObj M)) (nerve (SingleObj M'))) (x, y),
      v ≫ kEnd.toCell 2 (externalProduct (nerve (SingleObj M)) (nerve (SingleObj M'))) (x, y) =
        SSet.const
          (ComposableArrows.mk₁ (X₀ := SingleObj.star M) (X₁ := SingleObj.star M) g,
            ComposableArrows.mk₁ (X₀ := SingleObj.star M') (X₁ := SingleObj.star M') g')) ↔
      g = 1 ∧ g' = 1 := by
  refine (exists_point_kEnd_two_externalProduct_iff _ _ x y _ _).trans ?_
  have key : ∀ (L : Type) [Monoid L] (l : L) (z : (nerve (SingleObj L)) _⦋0⦌),
      ComposableArrows.mk₁ (X₀ := SingleObj.star L) (X₁ := SingleObj.star L) l =
        (nerve (SingleObj L)).σ 0 z ↔ l = 1 := by
    intro L _ l z
    refine ⟨fun h => eq_one_of_σ_eq_mk₁ L l z h.symm, ?_⟩
    rintro rfl
    obtain ⟨c, rfl⟩ := nerveEquiv.symm.surjective z
    exact (nerve.σ₀_mk₀_eq c).symm
  exact and_congr (key M g x) (key M' g' y)

/-- In the double nerve of the product of the monoid of natural numbers under multiplication
with itself, the square of `(2, 1)` is not a `2`-endomorphism of the object. -/
theorem not_exists_point_kEnd_two_nat (x y : (nerve (SingleObj ℕ)) _⦋0⦌) :
    ¬ ∃ v : Δ[0] ⟶ kEnd 2 (externalProduct (nerve (SingleObj ℕ)) (nerve (SingleObj ℕ))) (x, y),
      v ≫ kEnd.toCell 2 (externalProduct (nerve (SingleObj ℕ)) (nerve (SingleObj ℕ))) (x, y) =
        SSet.const
          (ComposableArrows.mk₁ (X₀ := SingleObj.star ℕ) (X₁ := SingleObj.star ℕ) (2 : ℕ),
            ComposableArrows.mk₁ (X₀ := SingleObj.star ℕ) (X₁ := SingleObj.star ℕ) (1 : ℕ)) := by
  intro h
  exact absurd ((exists_point_kEnd_two_monoid_iff ℕ ℕ 2 1 x y).1 h).1 (by decide)

open CubeBoundary in
/-- The case `0 < k < N`, in which the `k`-cell lies in the first `k` directions and not in the
others. In the external product of `X` and `Y` the `1`-morphisms are the pairs of an edge of `X`
and a vertex of `Y`, and such a pair `(a, y')` is a `1`-endomorphism of the object `(x, y)`
exactly when `a` is a loop at `x` and `y'` is `y`: both ends of the edge are constrained, the
edge itself is not, and in the direction `1`, where the cell is a point, nothing degenerates. -/
theorem exists_point_kEnd_one_externalProduct_iff (X Y : SSet.{u}) (x : X _⦋0⦌) (y : Y _⦋0⦌)
    (a : X _⦋1⦌) (y' : Y _⦋0⦌) :
    (∃ v : Δ[0] ⟶ kEnd 1 (externalProduct X Y) (x, y),
      v ≫ kEnd.toCell 1 (externalProduct X Y) (x, y) = SSet.const (a, y')) ↔
      X.δ 1 a = x ∧ X.δ 0 a = x ∧ y' = y := by
  refine (exists_point_kEnd_iff_faces 1 (externalProduct X Y) (x, y)
    (hasConstantPaths_externalProduct X Y) (a, y')).trans ?_
  -- the two faces in the direction `0`, along the two vertices of `⦋1⦌`
  have hface : ∀ (δ : ℕ) (hδ : δ ≤ (cellIndex 2 1 (0 : Fin 2)).len),
      ((externalProduct X Y).map (faceHom (cellIndex 2 1) 0 δ hδ).op).app (op ⦋0⦌) (a, y') =
        (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ ⟨δ, Nat.lt_succ_of_le hδ⟩).op a, y') := by
    intro δ hδ
    refine Prod.ext rfl ?_
    change Y.map (𝟙 ⦋0⦌).op y' = y'
    simp
  have hdeg : ((externalProduct X Y).map (toZero (zeroAt (cellIndex 2 1) 0)).op).app (op ⦋0⦌)
      (x, y) = ((x, y) : X _⦋0⦌ × Y _⦋0⦌) := by
    have h1 : ((⦋0⦌ : SimplexCategory).const ⦋0⦌ 0) = 𝟙 _ :=
      SimplexCategory.isTerminalZero.hom_ext _ _
    refine Prod.ext ?_ ?_
    · change X.map ((⦋0⦌ : SimplexCategory).const ⦋0⦌ 0).op x = x
      rw [h1]
      simp
    · change Y.map ((⦋0⦌ : SimplexCategory).const ⦋0⦌ 0).op y = y
      rw [h1]
      simp
  have hδ1 : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ 1 := by
    ext i : 3
    fin_cases i
    rfl
  have hδ0 : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ 0 := by
    ext i : 3
    fin_cases i
    rfl
  constructor
  · intro h
    have h0 := (hface 0 (Nat.zero_le _)).symm.trans
      ((h 0 (by decide) 0 (Nat.zero_le _)).trans hdeg)
    have h1 := (hface 1 (le_refl _)).symm.trans ((h 0 (by decide) 1 (le_refl _)).trans hdeg)
    refine ⟨?_, ?_, congrArg Prod.snd h0⟩
    · have h0' := congrArg Prod.fst h0
      simpa [SimplicialObject.δ, ← hδ1] using h0'
    · have h1' := congrArg Prod.fst h1
      simpa [SimplicialObject.δ, ← hδ0] using h1'
  · rintro ⟨h1, h0, rfl⟩ i hi δ hδ
    obtain rfl : i = 0 := Fin.ext (by omega)
    rw [hface δ hδ, hdeg]
    refine Prod.ext ?_ rfl
    have hδ' : δ ≤ 1 := hδ
    obtain rfl | rfl : δ = 0 ∨ δ = 1 := by omega
    · change X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op a = x
      rw [hδ1]
      exact h1
    · change X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op a = x
      rw [hδ0]
      exact h0

/-- An example with `0 < k < N`. In the external product of the nerve of a monoid `M` with a
simplicial set `Y`, every element `g` of `M`, paired with a vertex `y` of `Y`, is a
`1`-endomorphism of the object over `y`; it need not be the unit of `M`, unlike for `k = 2`. -/
theorem exists_point_kEnd_one_monoid (M : Type) [Monoid M] (Y : SSet.{0}) (g : M)
    (x : (nerve (SingleObj M)) _⦋0⦌) (y : Y _⦋0⦌) :
    ∃ v : Δ[0] ⟶ kEnd 1 (externalProduct (nerve (SingleObj M)) Y) (x, y),
      v ≫ kEnd.toCell 1 (externalProduct (nerve (SingleObj M)) Y) (x, y) =
        SSet.const
          (ComposableArrows.mk₁ (X₀ := SingleObj.star M) (X₁ := SingleObj.star M) g, y) := by
  have hsub : Subsingleton ((nerve (SingleObj M)) _⦋0⦌) :=
    (nerveEquiv (C := SingleObj M)).subsingleton
  exact (exists_point_kEnd_one_externalProduct_iff _ Y x y _ y).2
    ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, rfl⟩

/-- A non-example with `0 < k < N`. In the external product of the nerve of the ordered set
`{0 < 1}` with a simplicial set `Y`, the arrow from `0` to `1`, paired with a vertex `y` of `Y`,
is not a `1`-endomorphism of the object `(0, y)`: its target is not `0`. -/
theorem not_exists_point_kEnd_one_arrow (Y : SSet.{0}) (y : Y _⦋0⦌) :
    ¬ ∃ v : Δ[0] ⟶ kEnd 1 (externalProduct (nerve (Fin 2)) Y)
        (ComposableArrows.mk₀ (0 : Fin 2), y),
      v ≫ kEnd.toCell 1 (externalProduct (nerve (Fin 2)) Y)
          (ComposableArrows.mk₀ (0 : Fin 2), y) =
        SSet.const (ComposableArrows.mk₁ (homOfLE (zero_le_one' (Fin 2))), y) := by
  intro h
  have h0 := ((exists_point_kEnd_one_externalProduct_iff _ Y _ y _ y).1 h).2.1
  have h1 := congrArg (fun t : ComposableArrows (Fin 2) 0 => t.obj 0) h0
  exact absurd h1 (by decide)

open CubeBoundary in
/-- An example of the source's kind with `k` arbitrary: in the `k`-fold bar construction of an
additive commutative monoid `A`, a `k`-fold Segal space with one object whose `k`-morphisms are
the elements of `A`, every `k`-morphism is a `k`-endomorphism of the object. -/
theorem exists_point_kEnd_bar (k : ℕ) (A : Type u) [AddCommMonoid A] (x : (bar k A).Obj)
    (c : ((bar k A).obj (op (cellIndex k k))) _⦋0⦌) :
    ∃ v : Δ[0] ⟶ kEnd k (bar k A) x, v ≫ kEnd.toCell k (bar k A) x = SSet.const c := by
  refine (exists_point_kEnd_iff_faces k (bar k A) x (fun d => hasConstantPaths_discrete _) c).2
    fun i hi δ hδ => ?_
  have h0 : (zeroAt (cellIndex k k) i i).len = 0 := (zeroAt_len _ i i).trans (if_pos rfl)
  exact (barSet.eq_zero_of_len_eq_zero h0 _).trans (barSet.eq_zero_of_len_eq_zero h0 _).symm

/-- When the simplicial set of homotopy coherent maps out of the boundary of the `k`-cell
receives at most one map from every simplicial set, the condition on the boundary is empty: the
map from the space of `k`-endomorphisms of `x` to the space of `k`-morphisms is a weak homotopy
equivalence. -/
theorem isWeakEquivalence_toCell_of_hom_ext (k : ℕ) (C : NUpleSimplicialSpace.{u} N) (x : C.Obj)
    (hext : ∀ (K : SSet.{u}) (φ ψ : K ⟶ coherentNat (representableBoundary.{u} (cellIndex N k))
        C), φ = ψ) :
    IsWeakEquivalence (kEnd.toCell k C x) := by
  have hB : HasConstantPaths (coherentNat (representableBoundary.{u} (cellIndex N k)) C) :=
      fun K Φ => hext _ _ _
  let f := coherentNat.precomp (representableBoundaryι.{u} (cellIndex N k)) C
  let g : Δ[0] ⟶ coherentNat (representableBoundary.{u} (cellIndex N k)) C :=
    SSet.const (coherentNat.ofNatTrans ((representableBoundary.{u} (cellIndex N k)).constAt x))
  have w : 𝟙 (coherentNat (representable.{u} (cellIndex N k)) C) ≫ f =
      SSet.stdSimplex.isTerminalObj₀.from (coherentNat (representable.{u} (cellIndex N k)) C) ≫
          g := hext _ _ _
  have hiso : IsIso (Limits.pullback.lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _) w) := by
    refine ⟨Limits.pullback.fst f g, Limits.pullback.lift_fst _ _ _, ?_⟩
    apply Limits.pullback.hom_ext
    · rw [Category.assoc, Limits.pullback.lift_fst, Category.comp_id, Category.id_comp]
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have h1 : IsWeakEquivalence (hoPullback.lift w) :=
    (hB.isWeakEquivalence_hoPullback_lift_iff f g w).2 (isWeakEquivalence_of_isIso _)
  have h2 : IsWeakEquivalence (pointedMapSpace.forget (representableBoundaryι.{u} (cellIndex N k))
      C x) := by
    refine IsWeakEquivalence.of_comp_left h1 ?_
    have e : hoPullback.lift w ≫ pointedMapSpace.forget (representableBoundaryι.{u} (cellIndex N
        k)) C x = 𝟙 _ :=
      hoPullback.lift_fst w
    rw [e]
    exact isWeakEquivalence_id _
  exact h2.comp (CellSanity.isWeakEquivalence_evalAt_representable (cellIndex N k) C)

/-- The value on a `k`-fold delooping. In the `k`-fold bar construction of an additive
commutative monoid `A`, whose level `(1, …, 1)` is the discrete space on `A`, the space of
`k`-endomorphisms of the object is that level: the map to the underlying `k`-morphism is a weak
homotopy equivalence, so that the space of `k`-endomorphisms is homotopy discrete with the
elements of `A` as its components. -/
theorem isWeakEquivalence_toCell_bar (k : ℕ) (A : Type u) [AddCommMonoid A] (x : (bar k A).Obj) :
    IsWeakEquivalence (kEnd.toCell k (bar k A) x) :=
  isWeakEquivalence_toCell_of_hom_ext k (bar k A) x fun _ φ ψ =>
    coherentNat_cellBoundary_hom_ext (V := barSet k A)
      (fun S i _ hS => ⟨fun a b =>
        (barSet.eq_zero_of_len_eq_zero (i := i) (by rw [hS]) a).trans
          (barSet.eq_zero_of_len_eq_zero (i := i) (by rw [hS]) b).symm⟩) φ ψ

/-- When all of the source is base, a pointed map is nothing but a path to the constant map, so
the space of pointed maps is weakly contractible: it remembers the path and not only the path
component of the restriction. -/
theorem isWeakEquivalence_toUnit_pointedMapSpace_id (A C : NUpleSimplicialSpace.{u} N)
    (x : C.Obj) : IsWeakEquivalence (toUnit (pointedMapSpace (𝟙 A) C x)) := by
  have : IsIso (coherentNat.precomp (𝟙 A) C) := by rw [coherentNat.precomp_id]; infer_instance
  have : IsIso (toUnit (Δ[0] : SSet.{u})) :=
    Limits.isIso_of_isTerminal SSet.stdSimplex.isTerminalObj₀ isTerminalTensorUnit _
  rw [← toUnit_unique (hoPullback.snd _ _ ≫ toUnit Δ[0]) (toUnit (pointedMapSpace (𝟙 A) C x))]
  exact (isWeakEquivalence_hoPullback_snd_of_isIso (coherentNat.precomp (𝟙 A) C) _).comp
    (isWeakEquivalence_of_isIso _)

/-- Pointed maps out of a source whose base has a weakly contractible space of maps to `C` are
all maps. -/
theorem isWeakEquivalence_forget_of_toUnit {A₀ A : NUpleSimplicialSpace.{u} N} (j : A₀ ⟶ A)
    (C : NUpleSimplicialSpace.{u} N) (hK : ∀ d, SSet.KanComplex (C.obj d))
    (h : IsWeakEquivalence (toUnit (coherentNat A₀ C))) (x : C.Obj) :
    IsWeakEquivalence (pointedMapSpace.forget j C x) := by
  have := coherentNat.kanComplex_of_kanComplex (F := A₀) hK
  have := coherentNat.kanComplex_of_kanComplex (F := A) hK
  exact isWeakEquivalence_hoPullback_fst_of_toUnit h _ _

/-- The identity of the zero multi-index is universal for the diagram at one point. -/
def pointUniversal (N : ℕ) :
    UniversalElement (PointPair.one.{u} (Fin N → SimplexCategory)ᵒᵖ) (op (zeroIndex N)) where
  elt := ULift.up PUnit.unit
  arrow {d} _ := (toZero d.unop).op
  map_arrow _ := rfl
  arrow_map f := Quiver.Hom.unop_inj (funext fun _ => Subsingleton.elim _ _)

/-- The source's pointed functors out of a category with two objects and no other cells: one of
the two objects goes to `x`, and the functor is then the value at the other one. -/
theorem isWeakEquivalence_forget_evalAt_pair (C : NUpleSimplicialSpace.{u} N)
    (hK : ∀ d, SSet.KanComplex (C.obj d)) (x : C.Obj) (b : Bool) :
    IsWeakEquivalence (pointedMapSpace.forget
      (Functor.whiskerRight (PointPair.incl b) discrete) C x ≫
        coherentNat.evalAt (op (zeroIndex N)) (PointPair.vertex (!b) (op (zeroIndex N)))) :=
  PointPair.isWeakEquivalence_fst_evalAt (pointUniversal N) C hK b _

/-- The vertex of the boundary of the `1`-cell at one of its two ends. -/
def endVertex (hN : 0 < N) (b : Bool) (m : (Fin N → SimplexCategory)ᵒᵖ) :
    (representableBoundaryPresheaf.{u} (cellIndex N 1)).obj m :=
  ⟨ULift.up fun i => SimplexCategory.const (m.unop i) (cellIndex N 1 i)
      (bif b then Fin.last _ else 0),
    (mem_cubeBoundary_iff _).2 ⟨⟨0, hN⟩, Nat.one_pos, fun hs => by
      have h1 : (cellIndex N 1 ⟨0, hN⟩).len = 1 := by simp [cellIndex]
      cases b
      · obtain ⟨t, ht⟩ := hs (Fin.last _)
        have h2 := congrArg Fin.val ht
        simp [h1] at h2
      · obtain ⟨t, ht⟩ := hs 0
        have h2 := congrArg Fin.val ht
        simp [h1] at h2⟩⟩

/-- The two ends of the `1`-cell, as a map from a pair of points to its boundary. -/
def endsMap (hN : 0 < N) :
    PointPair.two.{u} (Fin N → SimplexCategory)ᵒᵖ ⟶
      (representableBoundaryPresheaf.{u} (cellIndex N 1)).toFunctor where
  app m := ↾fun p => endVertex hN p.down m
  naturality m m' f := by
    ext ⟨b⟩
    exact Subtype.ext (ULift.ext _ _ (funext fun i => SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ rfl)))

/-- The boundary of the `1`-cell is two points. -/
theorem isIso_endsMap (hN : 0 < N) : IsIso (endsMap.{u} hN) := by
  have : ∀ m, IsIso ((endsMap.{u} hN).app m) := fun m => by
    rw [isIso_iff_bijective]
    have h1 : (cellIndex N 1 ⟨0, hN⟩).len = 1 := by simp [cellIndex]
    constructor
    · rintro ⟨b⟩ ⟨b'⟩ h
      have h2 : ((bif b then Fin.last _ else 0 : Fin ((cellIndex N 1 ⟨0, hN⟩).len + 1)) : ℕ) =
          (bif b' then Fin.last _ else 0 : Fin ((cellIndex N 1 ⟨0, hN⟩).len + 1)) :=
        congrArg (fun t => (((t.1).down ⟨0, hN⟩).toOrderHom 0 : ℕ)) h
      cases b <;> cases b' <;> first | rfl | simp [h1] at h2
    · intro g
      obtain ⟨i, hi, hg⟩ := (mem_cubeBoundary_iff g.1).1 g.2
      obtain rfl : i = ⟨0, hN⟩ := Fin.ext (by change (i : ℕ) = 0; omega)
      obtain ⟨j, hj⟩ := exists_eq_const_of_not_surjective h1 (g.1.down ⟨0, hN⟩) hg
      refine ⟨ULift.up (decide ((j : ℕ) = 1)), Subtype.ext (ULift.ext _ _ (funext fun i => ?_))⟩
      ext t : 3
      apply Fin.ext
      rcases eq_or_ne i ⟨0, hN⟩ with rfl | hne
      · have hj' := congrArg (fun t' => (t'.toOrderHom t : ℕ)) hj
        have := j.isLt
        refine Eq.trans ?_ hj'.symm
        change ((bif decide ((j : ℕ) = 1) then Fin.last _ else 0 : Fin _) : ℕ) = (j : ℕ)
        rcases (show (j : ℕ) = 0 ∨ (j : ℕ) = 1 by omega) with hj0 | hj1
        · simp [hj0]
        · simp [hj1, h1]
      · have hi0 : (cellIndex N 1 i).len = 0 := by
          have : ¬ (i : ℕ) < 1 := fun h => hne (Fin.ext (by change (i : ℕ) = 0; omega))
          simp [cellIndex, this]
        have ha := ((g.1.down i).toOrderHom t).isLt
        change ((bif decide ((j : ℕ) = 1) then Fin.last _ else 0 : Fin _) : ℕ) = _
        cases decide ((j : ℕ) = 1) <;> simp only [cond_true, cond_false, Fin.val_last, Fin.val_zero] <;> omega
  exact NatIso.isIso_of_isIso_app _

/-- The source's formula for `k = 1`: the space of `1`-endomorphisms of `x` is the homotopy fibre
over `(x, x)` of the source and target map from the space of `1`-morphisms to the pairs of
objects, compatibly with the underlying `1`-morphisms, for every target with Kan levels. -/
theorem exists_kEnd_one_equivalence (hN : 0 < N) (C : NUpleSimplicialSpace.{u} N)
    (hK : ∀ d, SSet.KanComplex (C.obj d)) (x : C.Obj) :
    let s : zeroIndex N ⟶ cellIndex N 1 := fun i => SimplexCategory.const ⦋0⦌ _ 0
    let t : zeroIndex N ⟶ cellIndex N 1 := fun i => SimplexCategory.const ⦋0⦌ _ (Fin.last _)
    let E := hoPullback (lift (C.map s.op) (C.map t.op))
      (lift (SSet.const x) (SSet.const x) : Δ[0] ⟶ _)
    ∃ (M : SSet.{u}) (a : kEnd 1 C x ⟶ M) (b : E ⟶ M) (p : M ⟶ C.obj (op (cellIndex N 1))),
      IsWeakEquivalence a ∧ IsWeakEquivalence b ∧ a ≫ p = kEnd.toCell 1 C x ∧
        b ≫ p = hoPullback.fst _ _ := by
  intro s t E
  let w : UniversalElement (representablePresheaf.{u} (cellIndex N 1)) (op (cellIndex N 1)) :=
    { elt := ULift.up (𝟙 (cellIndex N 1))
      arrow := fun p => p.down.op
      map_arrow := fun p => ULift.ext _ _ (Category.comp_id p.down)
      arrow_map := fun f => congrArg Quiver.Hom.op (Category.comp_id f.unop) }
  let B := representableBoundary.{u} (cellIndex N 1)
  let r : coherentNat (representablePresheaf.{u} (cellIndex N 1) ⋙ discrete) C ⟶ coherentNat B C :=
    coherentNat.precomp (representableBoundaryι.{u} (cellIndex N 1)) C
  let g : Δ[0] ⟶ coherentNat B C := SSet.const (coherentNat.ofNatTrans (B.constAt x))
  let v (b : Bool) : (B.obj (op (zeroIndex N))) _⦋0⦌ := endVertex hN b (op (zeroIndex N))
  let e : coherentNat B C ⟶ C.obj (op (zeroIndex N)) ⊗ C.obj (op (zeroIndex N)) :=
    lift (coherentNat.evalAt (op (zeroIndex N)) (v false))
      (coherentNat.evalAt (op (zeroIndex N)) (v true))
  have he : IsWeakEquivalence e := by
    have := isIso_endsMap.{u} hN
    let φ := asIso (Functor.whiskerRight (endsMap.{u} hN) discrete)
    have hφ : IsIso (coherentNat.precomp φ.hom C) := ⟨coherentNat.precomp φ.inv C,
      by rw [← coherentNat.precomp_comp, φ.inv_hom_id, coherentNat.precomp_id],
      by rw [← coherentNat.precomp_comp, φ.hom_inv_id, coherentNat.precomp_id]⟩
    have e' : coherentNat.precomp φ.hom C ≫
        lift (coherentNat.evalAt (G := C) (op (zeroIndex N))
            (PointPair.vertex false (op (zeroIndex N))))
          (coherentNat.evalAt (G := C) (op (zeroIndex N))
            (PointPair.vertex true (op (zeroIndex N)))) = e := by
      rw [comp_lift, coherentNat.precomp_evalAt, coherentNat.precomp_evalAt]
      rfl
    rw [← e']
    exact (@isWeakEquivalence_of_isIso _ _ _ hφ).comp
      (PointPair.isWeakEquivalence_evalAt_pair (pointUniversal N) C hK)
  have := coherentNat.kanComplex_of_kanComplex (F := B) hK
  have := coherentNat.kanComplex_of_kanComplex
    (F := representablePresheaf.{u} (cellIndex N 1) ⋙ discrete) hK
  have : SSet.KanComplex (C.obj (op (cellIndex N 1))) := hK _
  have : SSet.KanComplex (C.obj (op (zeroIndex N))) := hK _
  have : SSet.KanComplex (C.obj (op (zeroIndex N)) ⊗ C.obj (op (zeroIndex N))) :=
    kanComplex_tensor _ _
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  have hs : w.coherentNatSection C ≫ r ≫ e = lift (C.map s.op) (C.map t.op) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, Category.assoc, lift_fst, lift_fst]
      exact (congrArg (w.coherentNatSection C ≫ ·) (coherentNat.precomp_evalAt _ _ _)).trans
        (w.coherentNatSection_evalAt_elem C _)
    · rw [Category.assoc, Category.assoc, lift_snd, lift_snd]
      exact (congrArg (w.coherentNatSection C ≫ ·) (coherentNat.precomp_evalAt _ _ _)).trans
        (w.coherentNatSection_evalAt_elem C _)
  have hg : g ≫ e = lift (SSet.const x) (SSet.const x) := by
    have hz : ∀ b, g ≫ coherentNat.evalAt (op (zeroIndex N)) (v b) = SSet.const x := fun b => by
      rw [SSet.const_comp, coherentNat.evalAt_ofNatTrans]
      exact congrArg SSet.const (constAt_app_obj B x (v b))
    rw [comp_lift, hz, hz]
  have hr : r ≫ e = 𝟙 _ ≫ (r ≫ e) := (Category.id_comp _).symm
  refine ⟨hoPullback (r ≫ e) (g ≫ e),
    hoPullback.map (f := r) (g := g) (𝟙 _) (𝟙 _) e hr (Category.id_comp _).symm,
    hoPullback.map (w.coherentNatSection C) (𝟙 _) (𝟙 _) (by rw [Category.comp_id, hs])
      (by rw [Category.comp_id, Category.id_comp, hg]),
    hoPullback.fst _ _ ≫ coherentNat.evalAt (op (cellIndex N 1)) w.elt, ?_, ?_, ?_, ?_⟩
  · exact isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_id _)
      (isWeakEquivalence_id _) he hr (Category.id_comp _).symm
  · exact isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (w.isWeakEquivalence_section C)
      (isWeakEquivalence_id _) (isWeakEquivalence_id _) _ _
  · exact (hoPullback.map_fst_assoc _ _ _ _ _ _).trans (congrArg (hoPullback.fst _ _ ≫ ·)
      (Category.id_comp _))
  · exact (hoPullback.map_fst_assoc _ _ _ _ _ _).trans ((congrArg (hoPullback.fst _ _ ≫ ·)
      (w.coherentNatSection_evalAt C)).trans (Category.comp_id _))

/-- Evaluation at an object of the family of constant maps at a family of objects is that
family. -/
theorem constAtMap_evalAt (A C : NUpleSimplicialSpace.{u} N) (a : A.Obj) :
    constAtMap A C ≫ coherentNat.evalAt (op (zeroIndex N)) a = 𝟙 _ := by
  ext Δ y
  change SSet.yonedaEquiv ((constFamily A (SSet.yonedaEquiv.symm y)).evalAt _ a) = y
  have hz : toZero (zeroIndex N) = 𝟙 (zeroIndex N) := funext fun _ => Subsingleton.elim _ _
  have h : (constFamily A (SSet.yonedaEquiv.symm y)).evalAt (op (zeroIndex N)) a =
      SSet.yonedaEquiv.symm y := by
    simp only [CoherentFamily.evalAt, constFamily]
    refine (CartesianMonoidalCategory.lift_snd_assoc _ _ _).trans ?_
    refine (CartesianMonoidalCategory.lift_snd_assoc _ _ _).trans ?_
    refine (Category.id_comp _).trans ?_
    change SSet.yonedaEquiv.symm y ≫ C.map (toZero (zeroIndex N)).op = _
    rw [hz, op_id, CategoryTheory.Functor.map_id, Category.comp_id]
  rw [h, Equiv.apply_symm_apply]

/-- A pointed map remembers the path: with two different edges from `x` to itself in the space of
objects of `C` there are two pointed maps with the same underlying map. -/
theorem exists_two_points_of_two_edges (C : NUpleSimplicialSpace.{u} N) (x : C.Obj)
    (e e' : SSet.Edge x x) (he : e.edge ≠ e'.edge) :
    ∃ v v' : Δ[0] ⟶ pointedMapSpace (𝟙 (NUpleSimplicialSpace.const N (Δ[0] : SSet.{u}))) C x,
      v ≠ v' ∧ v ≫ pointedMapSpace.forget _ C x = v' ≫ pointedMapSpace.forget _ C x := by
  let P : NUpleSimplicialSpace.{u} N := NUpleSimplicialSpace.const N (Δ[0] : SSet.{u})
  let γ (d : SSet.Edge x x) : Δ[1] ⟶ coherentNat P C :=
    SSet.yonedaEquiv.symm d.edge ≫ constAtMap P C
  have h₀ : ∀ d, intervalVertex 0 ≫ γ d = SSet.const (coherentNat.ofNatTrans (P.constAt x)) :=
    fun d => by
      rw [← Category.assoc, intervalVertex_zero_comp_edge, SSet.const_comp, constAtMap_app_vertex]
  have h₁ : ∀ d, intervalVertex 1 ≫ γ d = SSet.const (coherentNat.ofNatTrans (P.constAt x)) :=
    fun d => by
      rw [← Category.assoc, intervalVertex_one_comp_edge, SSet.const_comp, constAtMap_app_vertex]
  have hf : SSet.const (coherentNat.ofNatTrans (P.constAt x)) ≫ coherentNat.precomp (𝟙 P) C =
      (SSet.const (coherentNat.ofNatTrans (P.constAt x)) : Δ[0] ⟶ _) := by
    rw [coherentNat.precomp_id, Category.comp_id]
  let v (d : SSet.Edge x x) : Δ[0] ⟶ pointedMapSpace (𝟙 P) C x :=
    hoPullback.mk (SSet.const (coherentNat.ofNatTrans (P.constAt x))) (𝟙 _)
      (pathSpace.ofHom (γ d)) (by rw [pathSpace.ofHom_ev, hf]; exact (h₀ d).symm)
      (by rw [pathSpace.ofHom_ev, Category.id_comp]; exact (h₁ d).symm)
  refine ⟨v e, v e', fun h => he ?_,
    (hoPullback.mk_fst _ _ _ _ _).trans (hoPullback.mk_fst _ _ _ _ _).symm⟩
  have h1 := congrArg (fun w => w ≫ hoPullback.path _ _) h
  simp only [v, hoPullback.mk_path, pathSpace.ofHom] at h1
  have h2 := MonoidalClosed.curry_injective h1
  have h3 : γ e = γ e' := by
    have h4 := congrArg
      (fun w => lift (𝟙 Δ[1]) (SSet.stdSimplex.isTerminalObj₀.from Δ[1]) ≫ w) h2
    rwa [lift_fst_assoc, lift_fst_assoc, Category.id_comp, Category.id_comp] at h4
  have h5 := congrArg (fun w => w ≫ coherentNat.evalAt (op (zeroIndex N))
    (SSet.stdSimplex.obj₀Equiv.symm 0 : P.Obj)) h3
  simp only [γ, Category.assoc, constAtMap_evalAt, Category.comp_id] at h5
  exact SSet.yonedaEquiv.symm.injective h5

/-- A concrete loop space: in the constant diagram at the nerve of the additive monoid of the integers the pointed
maps from a point have two points over the constant map, by the loops `0` and `1`. -/
theorem exists_two_points_int :
    ∃ v v' : Δ[0] ⟶ pointedMapSpace (𝟙 (NUpleSimplicialSpace.const N (Δ[0] : SSet.{0})))
        (NUpleSimplicialSpace.const N (nerve (SingleObj (Multiplicative ℤ))))
        (nerveEquiv.symm (SingleObj.star (Multiplicative ℤ))),
      v ≠ v' ∧ v ≫ pointedMapSpace.forget _ _ _ = v' ≫ pointedMapSpace.forget _ _ _ := by
  refine exists_two_points_of_two_edges _ _
    (nerve.edgeMk (x := SingleObj.star (Multiplicative ℤ)) (y := SingleObj.star _)
      (1 : Multiplicative ℤ))
    (nerve.edgeMk (x := SingleObj.star (Multiplicative ℤ)) (y := SingleObj.star _)
      (Multiplicative.ofAdd (1 : ℤ) : Multiplicative ℤ)) fun h => ?_
  have h' : (1 : Multiplicative ℤ) = Multiplicative.ofAdd (1 : ℤ) := (bijective_nerve_edgeMk (SingleObj.star (Multiplicative ℤ)) _).injective (SSet.Edge.ext h)
  exact absurd h' (by decide)

open CubeBoundary in
/-- In a globular target the source and the target suffice, as for the globular boundary of the
`k`-cell in the source. Let `C` have discrete levels and be essentially constant after a `0`, as
an `N`-fold Segal space is. Then a `(k + 1)`-morphism of `C` is a `(k + 1)`-endomorphism of `x` as
soon as its two faces in the direction `k`, its source and its target, are identities of `x`. -/
theorem exists_point_kEnd_iff_source_target (P : (Fin N → SimplexCategory)ᵒᵖ ⥤ Type u)
    (hg : ∀ (i : Fin N) (l : Fin N → SimplexCategory),
      IsEssentiallyConstant ((freezeFunctor i l).op ⋙ P ⋙ discrete))
    (k : ℕ) (hk : k < N) (x : P.obj (op (zeroIndex N)))
    (c : P.obj (op (cellIndex N (k + 1)))) :
    (∃ v : Δ[0] ⟶ kEnd (k + 1) (P ⋙ discrete) x,
      v ≫ kEnd.toCell (k + 1) (P ⋙ discrete) x = SSet.const c) ↔
      ∀ (δ : ℕ) (hδ : δ ≤ (cellIndex N (k + 1) ⟨k, hk⟩).len),
        P.map (faceHom (cellIndex N (k + 1)) ⟨k, hk⟩ δ hδ).op c =
          P.map (toZero (zeroAt (cellIndex N (k + 1)) ⟨k, hk⟩)).op x := by
  refine (exists_point_kEnd_iff_faces (k + 1) (P ⋙ discrete) x
    (fun d => hasConstantPaths_discrete _) c).trans
    ⟨fun h δ hδ => h ⟨k, hk⟩ (Nat.lt_succ_self k) δ hδ, fun h i hi δ hδ => ?_⟩
  rcases eq_or_ne i ⟨k, hk⟩ with rfl | hne
  · exact h δ hδ
  have hik : (i : ℕ) < k := lt_of_le_of_ne (Nat.le_of_lt_succ hi) fun e => hne (Fin.ext e)
  let K := cellIndex N (k + 1)
  let Z : Fin N → SimplexCategory := fun j => if i < j then ⦋0⦌ else zeroAt K i j
  have eA : (freezeFunctor i K).obj K = zeroAt K i := by
    funext j
    rcases lt_trichotomy j i with hj | rfl | hj
    · simp [freezeFunctor, zeroAt, hj, hj.ne]
    · simp [freezeFunctor, zeroAt]
    · simp [freezeFunctor, zeroAt, hj.ne', not_lt.2 hj.le]
  have eB : (freezeFunctor i K).obj (zeroIndex N) = Z := by
    funext j
    rcases lt_trichotomy j i with hj | hj | hj
    · exact ((GlobularYoneda.freeze_obj_apply i j K _).trans (if_pos hj)).trans
        (((if_neg (not_lt.2 hj.le)).trans (if_neg hj.ne)).symm)
    · exact ((GlobularYoneda.freeze_obj_apply i j K _).trans ((if_neg hj.not_lt).trans (if_pos hj))).trans
        (((if_neg (not_lt.2 hj.le)).trans (if_pos hj)).symm)
    · exact ((GlobularYoneda.freeze_obj_apply i j K _).trans
        ((if_neg hj.asymm).trans (if_neg hj.ne'))).trans ((if_pos hj).symm)
  let q : zeroAt K i ⟶ Z :=
    eqToHom eA.symm ≫ (freezeFunctor i K).map (toZero K) ≫ eqToHom eB
  have hq : Function.Surjective (P.map q.op) := fun F => by
    have hs : Function.Surjective (P.map ((freezeFunctor i K).map (toZero K)).op) := fun p => by
      obtain ⟨a, ha⟩ := (hg i K K).bijective_mapπ₀.2 (SSet.π₀.mk p)
      obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective a
      refine ⟨y, ?_⟩
      rw [SSet.mapπ₀_mk] at ha
      exact (π₀DiscreteEquiv _).symm.injective ha
    obtain ⟨y, hy⟩ := hs (P.map (eqToHom eA).op F)
    refine ⟨P.map (eqToHom eB.symm).op y, ?_⟩
    have e : P.map q.op (P.map (eqToHom eB.symm).op y) = P.map (eqToHom eA.symm).op
        (P.map ((freezeFunctor i K).map (toZero K)).op y) := by
      rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp]
      simp [q]
    rw [e, hy, ← Functor.map_comp_apply, ← op_comp, eqToHom_trans, eqToHom_refl, op_id,
      Functor.map_id_apply]
  let r : Z ⟶ zeroAt K i := eqToHom eB.symm ≫
    (freezeFunctor i K).map (X := zeroIndex N) (Y := K)
      (fun j => SimplexCategory.const ⦋0⦌ (K j) 0) ≫ eqToHom eA
  have hr : r ≫ q = 𝟙 Z := by
    simp only [r, q, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Functor.map_comp_assoc]
    have e : ((fun j => SimplexCategory.const ⦋0⦌ (K j) 0) : zeroIndex N ⟶ K) ≫ toZero K =
        𝟙 (zeroIndex N) := funext fun _ => Subsingleton.elim _ _
    rw [e, CategoryTheory.Functor.map_id, Category.id_comp, eqToHom_trans, eqToHom_refl]
  obtain ⟨y, hy⟩ := hq (P.map (faceHom K i δ hδ).op c)
  have hkz : Z ⟨k, hk⟩ = ⦋0⦌ := if_pos hik
  let g := r ≫ faceHom K i δ hδ
  let δ' : ℕ := ((g ⟨k, hk⟩).toOrderHom 0 : ℕ)
  have h0 : δ' ≤ (K ⟨k, hk⟩).len := Nat.le_of_lt_succ ((g ⟨k, hk⟩).toOrderHom 0).isLt
  have hfac : g = collapseHom g ⟨k, hk⟩ ≫ faceHom K ⟨k, hk⟩ δ' h0 := by
    refine (collapseHom_comp_faceHom g _ δ' h0 fun t => ?_).symm
    obtain rfl : t = 0 := by
      have h1 : (Z ⟨k, hk⟩).len = 0 := by rw [hkz]
      exact Fin.ext (by have := t.isLt; simp only [Fin.val_zero]; omega)
    rfl
  have hy' : y = P.map (toZero Z).op x := by
    calc y = P.map r.op (P.map q.op y) := by
          rw [← Functor.map_comp_apply, ← op_comp, hr, op_id, Functor.map_id_apply]
      _ = P.map (r ≫ faceHom K i δ hδ).op c :=
          (congrArg (P.map r.op) hy).trans (Functor.map_comp_apply P _ _ c).symm
      _ = _ := by
          rw [show r ≫ faceHom K i δ hδ = g from rfl, hfac, op_comp, Functor.map_comp_apply,
            h δ' h0, ← Functor.map_comp_apply, ← op_comp]
          exact congrArg (fun g => P.map (Quiver.Hom.op g) x) (funext fun _ => Subsingleton.elim _ _)
  change P.map (faceHom K i δ hδ).op c = P.map (toZero (zeroAt K i)).op x
  rw [← hy, hy', ← Functor.map_comp_apply, ← op_comp]
  exact congrArg (fun g => P.map (Quiver.Hom.op g) x) (funext fun _ => Subsingleton.elim _ _)

/-- Two maps to the nerve of a codiscrete category are equal when they agree on vertices. -/
theorem nerve_codiscrete_hom_ext {X : SSet.{0}} {S : Type} {f g : X ⟶ nerve (Codiscrete S)}
    (h : ∀ x : X _⦋0⦌, f.app (op ⦋0⦌) x = g.app (op ⦋0⦌) x) : f = g := by
  ext Δ x i
  have key : ∀ f : X ⟶ nerve (Codiscrete S),
      (f.app Δ x : ComposableArrows (Codiscrete S) Δ.unop.len).obj i =
        (f.app (op ⦋0⦌) (X.map (SimplexCategory.const ⦋0⦌ Δ.unop i).op x) :
          ComposableArrows (Codiscrete S) 0).obj 0 := fun f =>
    (congrArg (fun t : ComposableArrows (Codiscrete S) 0 => t.obj 0)
      (ConcreteCategory.congr_hom (f.naturality (SimplexCategory.const ⦋0⦌ Δ.unop i).op) x)).symm
  exact congrArg Codiscrete.as ((key f).trans ((congrArg
    (fun t : ComposableArrows (Codiscrete S) 0 => t.obj 0) (h _)).trans (key g).symm))

/-- A function on the vertices of `X` with values in `S`, as a map from `X` to the nerve of the
groupoid with the set of objects `S` and exactly one arrow between any two objects. -/
def codiscreteMap {X : SSet.{0}} {S : Type} (a : X _⦋0⦌ → S) : X ⟶ nerve (Codiscrete S) where
  app Δ := ↾fun s => (Codiscrete.functor fun i : Fin (Δ.unop.len + 1) =>
    a (X.map (SimplexCategory.const ⦋0⦌ Δ.unop i).op s) :
      ComposableArrows (Codiscrete S) Δ.unop.len)
  naturality Δ Δ' f := by
    ext s i
    change a (X.map _ (X.map f s)) = a (X.map _ s)
    rw [← Functor.map_comp_apply]
    rfl

/-- On vertices the map of a function is that function. -/
theorem codiscreteMap_app_vertex {X : SSet.{0}} {S : Type} (a : X _⦋0⦌ → S) (p : X _⦋0⦌) :
    (codiscreteMap a).app (op ⦋0⦌) p = nerveEquiv.symm (Codiscrete.mk (a p)) := by
  refine ComposableArrows.ext₀ (congrArg (fun t => Codiscrete.mk (a t)) ?_)
  change X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op p = p
  rw [SimplexCategory.const_eq_id]
  simp

/-- The family of transformations from the point to the constant diagram at `Y`, with parameters
in `K`, of a map from `nerve D × K` to `Y`. -/
def nerveFamily {D : Type} [SmallCategory D] {K Y : SSet.{0}} (g : nerve D ⊗ K ⟶ Y) :
    CoherentFamily ((Functor.const D).obj (Δ[0] : SSet.{0})) ((Functor.const D).obj Y) K :=
  fun n σ => snd _ _ ≫ (SSet.yonedaEquiv.symm (show (nerve D) _⦋n⦌ from σ) ▷ K) ≫ g

set_option backward.isDefEq.respectTransparency false in
/-- The family of a map from `nerve D × K` to `Y` is coherent. -/
theorem nerveFamily_isCoherent {D : Type} [SmallCategory D] {K Y : SSet.{0}}
    (g : nerve D ⊗ K ⟶ Y) : (nerveFamily g).IsCoherent := by
  intro k n θ σ
  simp only [nerveFamily, Functor.const_obj_obj, Functor.const_obj_map]
  erw [MonoidalCategory.id_whiskerRight, Category.id_comp, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- Reparametrising the family of a map from `nerve D × K` is composing the map. -/
theorem nerveFamily_comap {D : Type} [SmallCategory D] {K K' Y : SSet.{0}} (κ : K' ⟶ K)
    (g : nerve D ⊗ K ⟶ Y) : (nerveFamily g).comap κ = nerveFamily (nerve D ◁ κ ≫ g) := by
  funext n σ
  simp only [nerveFamily, CoherentFamily.comap]
  erw [whiskerLeft_snd_assoc, whisker_exchange_assoc]

/-- A map from `nerve D × Δ[m]` to `Y` as an `m`-simplex of the space of homotopy coherent
transformations from the point to the constant diagram at `Y`. -/
def nerveSimplex {D : Type} [SmallCategory D] {Y : SSet.{0}} {m : ℕ} (g : nerve D ⊗ Δ[m] ⟶ Y) :
    (coherentNat ((Functor.const D).obj (Δ[0] : SSet.{0})) ((Functor.const D).obj Y)) _⦋m⦌ :=
  ⟨nerveFamily g, nerveFamily_isCoherent g⟩

/-- The end points of the path of a map from `nerve D × Δ[1]` to `Y`. -/
theorem intervalVertex_comp_nerveSimplex {D : Type} [SmallCategory D] {Y : SSet.{0}}
    (g : nerve D ⊗ Δ[1] ⟶ Y) (i : Fin 2) :
    intervalVertex i ≫ SSet.yonedaEquiv.symm (nerveSimplex g) =
      SSet.const (nerveSimplex (nerve D ◁ intervalVertex i ≫ g)) := by
  have hi : intervalVertex.{0} i = SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) := by
    apply SSet.yonedaEquiv.injective
    rw [intervalVertex, ← SSet.yonedaEquiv_symm_zero, Equiv.apply_symm_apply]
    rfl
  rw [hi, SSet.yonedaEquiv_symm_naturality_left, SSet.yonedaEquiv_symm_zero]
  exact congrArg SSet.const (Subtype.ext (nerveFamily_comap _ _))

/-- A pointed functor need not be strictly natural. The target is the constant diagram at a
contractible groupoid with two objects `true` and `false`, pointed by `true`. There is a pointed
map from the point to it that takes the value `true` at the level `0` and the value `false` at the
level `1`; the arrows of the groupoid join these values, but no natural transformation has them. -/
theorem exists_point_not_strict :
    ∃ v : Δ[0] ⟶ pointedMapSpace (𝟙 (NUpleSimplicialSpace.const 1 (Δ[0] : SSet.{0})))
        (NUpleSimplicialSpace.const 1 (nerve (Codiscrete Bool)))
        (nerveEquiv.symm (Codiscrete.mk true)),
      ∀ f, v ≫ pointedMapSpace.forget _ _ _ ≠ SSet.const (coherentNat.ofNatTrans f) := by
  let P : NUpleSimplicialSpace.{0} 1 := NUpleSimplicialSpace.const 1 (Δ[0] : SSet.{0})
  let C : NUpleSimplicialSpace.{0} 1 := NUpleSimplicialSpace.const 1 (nerve (Codiscrete Bool))
  let x : C.Obj := nerveEquiv.symm (Codiscrete.mk true)
  let D := (Fin 1 → SimplexCategory)ᵒᵖ
  let a : (nerve D ⊗ Δ[1]) _⦋0⦌ → Bool := fun p =>
    decide ((((p.1 : ComposableArrows D 0).obj 0).unop 0).len = 0) ||
      decide (SSet.stdSimplex.obj₀Equiv p.2 = 1)
  let g : nerve D ⊗ Δ[1] ⟶ nerve (Codiscrete Bool) := codiscreteMap a
  let φ (i : Fin 2) : (coherentNat P C) _⦋0⦌ := nerveSimplex (nerve D ◁ intervalVertex i ≫ g)
  have hφ : ∀ i, intervalVertex i ≫ SSet.yonedaEquiv.symm (nerveSimplex g) = SSet.const (φ i) :=
    intervalVertex_comp_nerveSimplex g
  have hg : ∀ (i : Fin 2) (p : (nerve D ⊗ Δ[0]) _⦋0⦌),
      (nerve D ◁ intervalVertex i ≫ g).app (op ⦋0⦌) p = nerveEquiv.symm (Codiscrete.mk
        (decide ((((p.1 : ComposableArrows D 0).obj 0).unop 0).len = 0) || decide (i = 1))) :=
    fun i p => by
      have h : SSet.stdSimplex.obj₀Equiv ((intervalVertex i).app (op ⦋0⦌) p.2) = i :=
        (congrArg _ (const_app_vertex _ _)).trans (Equiv.apply_symm_apply _ i)
      exact (codiscreteMap_app_vertex a (p.1, (intervalVertex i).app (op ⦋0⦌) p.2)).trans
        (congrArg (fun t => nerveEquiv.symm (Codiscrete.mk (_ || decide (t = 1)))) h)
  have h₁ : φ 1 = coherentNat.ofNatTrans (P.constAt x) := by
    have e : nerve D ◁ intervalVertex 1 ≫ g = SSet.const x := nerve_codiscrete_hom_ext fun p =>
      ((hg 1 p).trans (congrArg (fun b => nerveEquiv.symm (Codiscrete.mk b))
        (Bool.or_true _))).trans (const_app_vertex x p).symm
    refine Subtype.ext (funext fun n => funext fun σ => ?_)
    change snd _ _ ≫ (SSet.yonedaEquiv.symm (show (nerve D) _⦋n⦌ from σ) ▷ _) ≫ _ = _
    rw [e, SSet.comp_const, SSet.comp_const]
    exact (SSet.comp_const _ _).symm
  have h₀ : ∀ d : D, (coherentNat.evalAt (F := P) (G := C) d
      (SSet.stdSimplex.obj₀Equiv.symm 0)).app (op ⦋0⦌) (φ 0) =
        nerveEquiv.symm (Codiscrete.mk (decide ((d.unop 0).len = 0))) := fun d => by
    refine (hg 0 ((SSet.yonedaEquiv.symm (show (nerve D) _⦋0⦌ from ComposableArrows.mk₀ d)).app
      (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0), SSet.stdSimplex.obj₀Equiv.symm 0)).trans ?_
    rw [SSet.yonedaEquiv_symm_zero, const_app_vertex]
    exact congrArg (fun b => nerveEquiv.symm (Codiscrete.mk b)) (Bool.or_false _)
  refine ⟨hoPullback.mk (SSet.const (φ 0)) (𝟙 Δ[0])
    (pathSpace.ofHom (SSet.yonedaEquiv.symm (nerveSimplex g))) ?_ ?_, fun f hf => ?_⟩
  · refine (congrArg (SSet.const (φ 0) ≫ ·) (coherentNat.precomp_id P C)).trans ?_
    rw [Category.comp_id, pathSpace.ofHom_ev]
    exact (hφ 0).symm
  · rw [pathSpace.ofHom_ev, Category.id_comp]
    exact ((hφ 1).trans (congrArg SSet.const h₁)).symm
  · have h : φ 0 = coherentNat.ofNatTrans f := by
      have h' := congrArg (fun t => t.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0))
        ((hoPullback.mk_fst _ _ _ _ _).symm.trans hf)
      simpa only [const_app_vertex] using h'
    have hf' : f.app (op fun _ => ⦋0⦌) = f.app (op fun _ => ⦋1⦌) :=
      ((f.naturality (Quiver.Hom.op (fun _ => SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) :
        (op fun _ => ⦋0⦌ : D) ⟶ op fun _ => ⦋1⦌)).trans (Category.comp_id _)).symm.trans
          (Category.id_comp _)
    have h2 := fun d => (h₀ d).symm.trans ((congrArg _ h).trans
      (coherentNat.evalAt_ofNatTrans f _ _))
    have h3 := h2 (op fun _ => ⦋0⦌)
    rw [hf'] at h3
    have h4 := nerveEquiv.symm.injective (h3.trans (h2 (op fun _ => ⦋1⦌)).symm)
    simp at h4

end PointedSanity

end HigherCat
