import Canon.HigherCat.CoherentNat
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import Mathlib.CategoryTheory.Category.Cat

/-!
# Coherent families with values in nerves

A coherent family of maps into nerves of categories gives, at every object of the indexing
category, a map into a nerve, and, along every arrow, morphisms between the values at
corresponding vertices. These morphisms compose along composable arrows and are natural in the
edges of the source and of the parameter object.

## Main definitions

* `CobordismGeneral.NerveFamily.componentMap`: the map of a family at an object.
* `CobordismGeneral.NerveFamily.valueObj`, `CobordismGeneral.NerveFamily.valueHom`: the object
  and the morphism that a map into a nerve gives at a vertex and at an edge.
* `CobordismGeneral.NerveFamily.transport`: the morphism of a family along an arrow.

## Main results

* `CobordismGeneral.NerveFamily.transport_comp`, `CobordismGeneral.NerveFamily.transport_natural`.
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet

noncomputable section

namespace CobordismGeneral.NerveFamily

variable {C : Type} [SmallCategory C] {X Y : SSet.{0}}

/-- The object that a map into a nerve gives at a vertex. -/
def valueObj (f : X ⟶ nerve C) (x : X _⦋0⦌) : C := nerveEquiv (f.app _ x)

/-- The morphism that a map into a nerve gives at an edge. -/
def valueHom (f : X ⟶ nerve C) {x y : X _⦋0⦌} (e : Edge x y) : valueObj f x ⟶ valueObj f y :=
  nerve.homEquiv (e.map f)

/-- A degenerate edge gives an identity. -/
theorem valueHom_id (f : X ⟶ nerve C) (x : X _⦋0⦌) : valueHom f (Edge.id x) = 𝟙 _ :=
  (congrArg _ (Edge.map_id x f)).trans (nerve.homEquiv_id _)

/-- The edges of a triangle give a composite. -/
theorem valueHom_comp (f : X ⟶ nerve C) {x y z : X _⦋0⦌} {a : Edge x y} {b : Edge y z}
    {c : Edge x z} (h : Edge.CompStruct a b c) : valueHom f a ≫ valueHom f b = valueHom f c :=
  nerve.homEquiv_comp (h.map f)

/-- The morphism at an edge of a composite map is that at the image edge. -/
theorem valueHom_precomp (g : Y ⟶ X) (f : X ⟶ nerve C) {x y : Y _⦋0⦌} (e : Edge x y) :
    valueHom (g ≫ f) e = valueHom f (e.map g) :=
  rfl

/-- The morphism at an edge is that of the image edge, up to its endpoints. -/
theorem valueHom_heq (f : X ⟶ nerve C) {x y : X _⦋0⦌} (e : Edge x y) :
    HEq (valueHom f e) (f.app _ e.edge : ComposableArrows C 1).hom := by
  simp only [valueHom, nerve.homEquiv, Equiv.coe_fn_mk, Edge.map_edge]
  exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)

/-- The source of the image of an edge. -/
theorem valueObj_src (f : X ⟶ nerve C) {x y : X _⦋0⦌} (e : Edge x y) :
    (f.app _ e.edge : ComposableArrows C 1).left = valueObj f x :=
  congrArg nerveEquiv (e.map f).src_eq

/-- The target of the image of an edge. -/
theorem valueObj_tgt (f : X ⟶ nerve C) {x y : X _⦋0⦌} (e : Edge x y) :
    (f.app _ e.edge : ComposableArrows C 1).right = valueObj f y :=
  congrArg nerveEquiv (e.map f).tgt_eq

/-- A functor takes morphisms that differ by their endpoints to such morphisms. -/
theorem map_heq_map {C C' : Type*} [Category C] [Category C'] (P : C ⥤ C') {a b a' b' : C}
    (ha : a = a') (hb : b = b') {f : a ⟶ b} {f' : a' ⟶ b'} (h : HEq f f') :
    HEq (P.map f) (P.map f') := by
  subst ha hb
  rw [eq_of_heq h]

variable {C' : Type} [SmallCategory C']

/-- The morphism at an edge after a map of nerves is the image morphism. -/
theorem valueHom_nerveMap (P : C ⥤ C') (f : X ⟶ nerve C) {x y : X _⦋0⦌} (e : Edge x y) :
    valueHom (f ≫ nerveMap P) e = P.map (valueHom f e) := by
  obtain ⟨u, hu⟩ : ∃ u, u = e.map f := ⟨_, rfl⟩
  show nerve.homEquiv ((e.map f).map (nerveMap P)) = P.map (nerve.homEquiv (e.map f))
  rw [← hu]
  simp [nerve.homEquiv, eqToHom_map]
  rfl

variable {D : Type} [SmallCategory D] {F : D ⥤ SSet.{0}} {A : D ⥤ Cat.{0, 0}} {K : SSet.{0}}
  (φ : HigherCat.CoherentFamily F (A ⋙ nerveFunctor) K)

/-- A vertex of a standard simplex. -/
abbrev chainVertex (n : ℕ) (i : Fin (n + 1)) : (Δ[n] : SSet.{0}) _⦋0⦌ :=
  stdSimplex.obj₀Equiv.symm i

/-- The map of a family on the chain of length zero at an object. -/
def componentMap (d : D) : F.obj d ⊗ K ⟶ nerve (A.obj d) :=
  lift (fst _ _) (lift (SSet.const (chainVertex 0 0)) (snd _ _)) ≫ φ 0 (ComposableArrows.mk₀ d)

variable {φ} (hφ : φ.IsCoherent)

include hφ
/-- The object of a family at a vertex of a chain. -/
theorem apply_vertex {n : ℕ} (σ : ComposableArrows D n) (i : Fin (n + 1))
    (x : (F.obj σ.left) _⦋0⦌) (κ : K _⦋0⦌) :
    valueObj (φ n σ) (x, chainVertex n i, κ) =
      (A.map (σ.map (homOfLE (Fin.le_last i)))).toFunctor.obj (valueObj (componentMap φ (σ.obj i))
        ((F.map (σ.map (homOfLE (Fin.zero_le i)))).app _ x, κ)) := by
  have h := congrArg (fun g => g (⟨x, chainVertex 0 0, κ⟩ : (F.obj σ.left ⊗ Δ[0] ⊗ K) _⦋0⦌))
    (congrArg (fun g => ConcreteCategory.hom (NatTrans.app g (op ⦋0⦌)))
      (hφ 0 n (SimplexCategory.const ⦋0⦌ ⦋n⦌ i) σ))
  refine (congrArg nerveEquiv (Eq.trans ?_ h.symm)).trans ?_
  · congr 2
  · have e : (nerve D).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op σ =
        ComposableArrows.mk₀ (σ.obj i) := ComposableArrows.ext₀ rfl
    have e' : ∀ τ : ComposableArrows D 0, HEq (φ 0 τ) (φ 0 (ComposableArrows.mk₀ τ.left)) :=
      fun τ => by
        obtain ⟨d, rfl⟩ := nerveEquiv.symm.surjective τ
        rfl
    have e'' := eq_of_heq (e' ((nerve D).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op σ))
    rw [e'']
    rfl

/-- The product of two edges. -/
def prodEdge {X Y : SSet.{0}} {x x' : X _⦋0⦌} {y y' : Y _⦋0⦌} (a : Edge x x') (b : Edge y y') :
    Edge (X := X ⊗ Y) (x, y) (x', y') :=
  Edge.mk (X := X ⊗ Y) (a.edge, b.edge) (Prod.ext a.src_eq b.src_eq) (Prod.ext a.tgt_eq b.tgt_eq)

/-- The edge of a standard simplex between two vertices. -/
def stdEdge {n : ℕ} {i j : Fin (n + 1)} (h : i ≤ j) :
    Edge (X := (Δ[n] : SSet.{0})) (chainVertex n i) (chainVertex n j) :=
  Edge.mk (stdSimplex.edge n i j h)
    (stdSimplex.ext _ _ fun l ↦ by fin_cases l; rfl)
    (stdSimplex.ext _ _ fun l ↦ by fin_cases l; rfl)

/-- The edge over an edge of the simplex at a fixed vertex of source and parameter. -/
def chainEdge {X : SSet.{0}} {n : ℕ} (x : X _⦋0⦌) (κ : K _⦋0⦌) {i j : Fin (n + 1)} (h : i ≤ j) :
    Edge (X := X ⊗ Δ[n] ⊗ K) (x, chainVertex n i, κ) (x, chainVertex n j, κ) :=
  prodEdge (Edge.id x) (prodEdge (stdEdge h) (Edge.id κ))

/-- The source of a family on a chain of length one. -/
theorem transport_src {d d' : D} (g : d ⟶ d') (x : (F.obj d) _⦋0⦌) (κ : K _⦋0⦌) :
    valueObj (φ 1 (ComposableArrows.mk₁ g)) (x, chainVertex 1 0, κ) =
      (A.map g).toFunctor.obj (valueObj (componentMap φ d) (x, κ)) := by
  refine (apply_vertex hφ (ComposableArrows.mk₁ g) 0 x κ).trans ?_
  change (A.map g).toFunctor.obj
    (valueObj (componentMap φ d) ((F.map (𝟙 d)).app _ x, κ)) = _
  simp

/-- The target of a family on a chain of length one. -/
theorem transport_tgt {d d' : D} (g : d ⟶ d') (x : (F.obj d) _⦋0⦌) (κ : K _⦋0⦌) :
    valueObj (φ 1 (ComposableArrows.mk₁ g)) (x, chainVertex 1 1, κ) =
      valueObj (componentMap φ d') ((F.map g).app _ x, κ) := by
  refine (apply_vertex hφ (ComposableArrows.mk₁ g) 1 x κ).trans ?_
  change (A.map (𝟙 d')).toFunctor.obj
    (valueObj (componentMap φ d') ((F.map g).app _ x, κ)) = _
  simp

/-- The morphism that a family gives along an arrow at a vertex. -/
def transport {d d' : D} (g : d ⟶ d') {x : (F.obj d) _⦋0⦌} {y : (F.obj d') _⦋0⦌}
    (h : (F.map g).app _ x = y) (κ : K _⦋0⦌) :
    (A.map g).toFunctor.obj (valueObj (componentMap φ d) (x, κ)) ⟶
      valueObj (componentMap φ d') (y, κ) :=
  eqToHom (transport_src hφ g x κ).symm ≫
    valueHom (φ 1 (ComposableArrows.mk₁ g)) (chainEdge x κ (Fin.zero_le 1)) ≫
      eqToHom ((transport_tgt hφ g x κ).trans (by rw [h]))

/-- The morphism of a family at an edge of a chain is a passage along an arrow. -/
theorem apply_edge {n : ℕ} (σ : ComposableArrows D n) {i j : Fin (n + 1)} (hij : i ≤ j)
    (x : (F.obj σ.left) _⦋0⦌) (κ : K _⦋0⦌)
    {y : (F.obj (σ.obj i)) _⦋0⦌} {z : (F.obj (σ.obj j)) _⦋0⦌}
    (hy : (F.map (σ.map (homOfLE (Fin.zero_le i)))).app _ x = y)
    (hz : (F.map (σ.map (homOfLE hij))).app _ y = z) :
    HEq (valueHom (φ n σ) (chainEdge x κ hij))
      ((A.map (σ.map (homOfLE (Fin.le_last j)))).toFunctor.map
          (transport hφ (σ.map (homOfLE hij)) hz κ)) := by
  let θ : ⦋1⦌ ⟶ ⦋n⦌ := SimplexCategory.mkOfLe i j hij
  have h := congrArg (fun g => g (⟨(Edge.id x).edge, (stdEdge (n := 1) (Fin.zero_le 1)).edge,
      (Edge.id κ).edge⟩ : (F.obj σ.left ⊗ Δ[1] ⊗ K) _⦋1⦌))
    (congrArg (fun g => ConcreteCategory.hom (NatTrans.app g (op ⦋1⦌))) (hφ 1 n θ σ))
  have e' : ∀ τ : ComposableArrows D 1, HEq (φ 1 τ) (φ 1 (ComposableArrows.mk₁ τ.hom)) :=
    fun τ => by
      obtain ⟨_, _, f, rfl⟩ := ComposableArrows.mk₁_surjective τ
      rfl
  subst hy hz
  refine (valueHom_heq _ _).trans ?_
  have h1 : ((φ n σ).app _ (chainEdge x κ hij).edge : ComposableArrows (A.obj σ.right) 1) =
      (nerveMap (A.map (σ.map (homOfLE (Fin.le_last j)))).toFunctor).app _
        ((φ 1 (ComposableArrows.mk₁ (σ.map (homOfLE hij)))).app _
          (chainEdge ((F.map (σ.map (homOfLE (Fin.zero_le i)))).app _ x) κ
            (Fin.zero_le 1)).edge) := by
    refine Eq.trans ?_ (h.symm.trans ?_)
    · refine congrArg (fun a => (φ n σ).app _ a) (Prod.ext rfl (Prod.ext ?_ rfl))
      exact stdSimplex.ext _ _ fun l ↦ by fin_cases l <;> rfl
    · change (nerveMap _).app _ ((φ 1 ((nerve D).map θ.op σ)).app _ _) = _
      rw [eq_of_heq (e' ((nerve D).map θ.op σ))]
      exact congrArg (fun a => (nerveMap _).app _
          ((φ 1 (ComposableArrows.mk₁ (σ.map (homOfLE hij)))).app _
            (a, (stdEdge (n := 1) (Fin.zero_le 1)).edge, (Edge.id κ).edge)))
        (congrArg Edge.edge (Edge.map_id x (F.map (σ.map (homOfLE (Fin.zero_le i))))))
  refine (congr_arg_heq (fun u : ComposableArrows (A.obj σ.right) 1 => u.hom) h1).trans ?_
  change HEq ((A.map (σ.map (homOfLE (Fin.le_last j)))).toFunctor.map _) _
  refine map_heq_map _ ?_ ?_ ?_
  rotate_left 2
  · exact (valueHom_heq _ _).symm.trans
      (((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).symm.trans (heq_of_eq rfl))
  · exact (valueObj_src _ (chainEdge _ κ _)).trans (transport_src hφ _ _ κ)
  · refine (valueObj_tgt _ (chainEdge _ κ _)).trans ((transport_tgt hφ _ _ κ).trans rfl)

omit hφ in
/-- The image of a morphism along an identity is that morphism, up to its endpoints. -/
theorem map_id_heq {d : D} {a b : A.obj d} (u : a ⟶ b) :
    HEq ((A.map (𝟙 d)).toFunctor.map u) u := by
  rw [A.map_id]
  rfl

/-- At a fixed vertex of the chain a family is the component followed by the target's map. -/
theorem apply_constEdge {n : ℕ} (σ : ComposableArrows D n) (i : Fin (n + 1))
    {x x' : (F.obj σ.left) _⦋0⦌} (e : Edge x x') {κ κ' : K _⦋0⦌} (k : Edge κ κ')
    {y y' : (F.obj (σ.obj i)) _⦋0⦌} (e' : Edge y y')
    (he : (F.map (σ.map (homOfLE (Fin.zero_le i)))).app _ e.edge = e'.edge) :
    HEq (valueHom (φ n σ) (prodEdge e (prodEdge (Edge.id (chainVertex n i)) k)))
      ((A.map (σ.map (homOfLE (Fin.le_last i)))).toFunctor.map
        (valueHom (componentMap φ (σ.obj i)) (prodEdge e' k))) := by
  have h := congrArg (fun g => g (⟨e.edge, (Edge.id (chainVertex 0 0)).edge, k.edge⟩ :
      (F.obj σ.left ⊗ Δ[0] ⊗ K) _⦋1⦌))
    (congrArg (fun g => ConcreteCategory.hom (NatTrans.app g (op ⦋1⦌)))
      (hφ 0 n (SimplexCategory.const ⦋0⦌ ⦋n⦌ i) σ))
  have h' : ∀ τ : ComposableArrows D 0, HEq (φ 0 τ) (φ 0 (ComposableArrows.mk₀ τ.left)) :=
    fun τ => by
      obtain ⟨d, rfl⟩ := nerveEquiv.symm.surjective τ
      rfl
  refine (valueHom_heq _ _).trans ?_
  have h1 : ((φ n σ).app _ (prodEdge e (prodEdge (Edge.id (chainVertex n i)) k)).edge :
        ComposableArrows (A.obj σ.right) 1) =
      (nerveMap (A.map (σ.map (homOfLE (Fin.le_last i)))).toFunctor).app _
        ((componentMap φ (σ.obj i)).app _ (prodEdge e' k).edge) := by
    refine Eq.trans ?_ (h.symm.trans ?_)
    · refine congrArg (fun a => (φ n σ).app _ a) (Prod.ext rfl (Prod.ext ?_ rfl))
      exact stdSimplex.ext _ _ fun l ↦ by fin_cases l <;> rfl
    · change (nerveMap _).app _ ((φ 0 ((nerve D).map
        (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op σ)).app _ _) = _
      rw [eq_of_heq (h' ((nerve D).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op σ))]
      refine congrArg (fun a => (nerveMap _).app _
          ((φ 0 (ComposableArrows.mk₀ (σ.obj i))).app _ a)) (Prod.ext he (Prod.ext ?_ rfl))
      exact stdSimplex.ext _ _ fun l ↦ by fin_cases l <;> rfl
  refine (congr_arg_heq (fun u : ComposableArrows (A.obj σ.right) 1 => u.hom) h1).trans ?_
  exact map_heq_map _ (valueObj_src _ (prodEdge e' k)) (valueObj_tgt _ (prodEdge e' k))
    (valueHom_heq _ _).symm

/-- The product of two triangles. -/
def prodCompStruct {X Y : SSet.{0}} {x x' x'' : X _⦋0⦌} {y y' y'' : Y _⦋0⦌} {a : Edge x x'}
    {a' : Edge x' x''} {a'' : Edge x x''} {b : Edge y y'} {b' : Edge y' y''} {b'' : Edge y y''}
    (s : Edge.CompStruct a a' a'') (t : Edge.CompStruct b b' b'') :
    Edge.CompStruct (prodEdge a b) (prodEdge a' b') (prodEdge a'' b'') :=
  Edge.CompStruct.mk (X := X ⊗ Y) (s.simplex, t.simplex) (Prod.ext s.d₂ t.d₂)
    (Prod.ext s.d₀ t.d₀) (Prod.ext s.d₁ t.d₁)

/-- The morphisms along two arrows compose to the morphism along their composite. -/
theorem transport_comp {d d' d'' : D} (g : d ⟶ d') (g' : d' ⟶ d'') {x : (F.obj d) _⦋0⦌}
    {y : (F.obj d') _⦋0⦌} {z : (F.obj d'') _⦋0⦌} (hy : (F.map g).app _ x = y)
    (hz : (F.map g').app _ y = z) (hxz : (F.map (g ≫ g')).app _ x = z) (κ : K _⦋0⦌) :
    (A.map g').toFunctor.map (transport hφ g hy κ) ≫ transport hφ g' hz κ =
      eqToHom (by simp) ≫ transport hφ (g ≫ g') hxz κ := by
  let σ := ComposableArrows.mk₂ g g'
  have T : Edge.CompStruct (stdEdge (n := 2) (i := 0) (j := 1) (by decide))
      (stdEdge (n := 2) (i := 1) (j := 2) (by decide))
      (stdEdge (n := 2) (i := 0) (j := 2) (by decide)) :=
    Edge.CompStruct.mk (stdSimplex.objEquiv.symm (𝟙 _))
      (stdSimplex.ext _ _ fun l ↦ by fin_cases l <;> rfl)
      (stdSimplex.ext _ _ fun l ↦ by fin_cases l <;> rfl)
      (stdSimplex.ext _ _ fun l ↦ by fin_cases l <;> rfl)
  have h := valueHom_comp (φ 2 σ) (prodCompStruct (Edge.CompStruct.idCompId x)
    (prodCompStruct T (Edge.CompStruct.idCompId κ)))
  have hx : (F.map (σ.map (homOfLE (Fin.zero_le (0 : Fin 3))))).app _ x = x := by
    rw [Subsingleton.elim (homOfLE _) (𝟙 _), σ.map_id, F.map_id]
    rfl
  have hgg : ∀ h : (0 : Fin 3) ≤ 2, σ.map (homOfLE h) = g ≫ g' := fun _ => rfl
  have h01 := apply_edge hφ σ (i := 0) (j := 1) (by decide) x κ hx hy
  have h12 := apply_edge hφ σ (i := 1) (j := 2) (by decide) x κ (y := y) (z := z) hy hz
  have h02 := apply_edge hφ σ (i := 0) (j := 2) (by decide) x κ hx
    (z := z) ((congrArg (fun u => (F.map u).app _ x) (hgg _)).trans hxz)
  have h22 : ∀ hle : (2 : Fin 3) ≤ Fin.last 2, σ.map (homOfLE hle) = 𝟙 d'' := fun _ => σ.map_id _
  have hid : ∀ {a b : A.obj (σ.obj 2)} (u : a ⟶ b) (w : σ.obj 2 ⟶ σ.obj 2), w = 𝟙 _ →
      HEq ((A.map w).toFunctor.map u) u := fun u w hw => by
    subst hw
    exact map_id_heq u
  refine eq_of_heq (HEq.trans ?_ (eqToHom_comp_heq _ _).symm)
  refine HEq.trans (heq_comp ?_ ?_ ?_ h01.symm ((hid _ _ (h22 le_rfl)).symm.trans h12.symm)) ?_
  · rw [apply_vertex hφ σ 0 x κ]
    change _ = (A.map (g ≫ g')).toFunctor.obj
      (valueObj (componentMap φ d) ((F.map (𝟙 d)).app _ x, κ))
    simp
  · rw [apply_vertex hφ σ 1 x κ]
    change _ = (A.map g').toFunctor.obj (valueObj (componentMap φ d') ((F.map g).app _ x, κ))
    rw [hy]
  · rw [apply_vertex hφ σ 2 x κ]
    change _ = (A.map (𝟙 d'')).toFunctor.obj
      (valueObj (componentMap φ d'') ((F.map (g ≫ g')).app _ x, κ))
    rw [hxz]
    simp
  refine (heq_of_eq h).trans ?_
  exact (h02.trans (hid _ _ (h22 le_rfl))).trans (heq_of_eq rfl)

/-- The passage along an arrow is natural in the edges of source and parameter. -/
theorem transport_natural {d d' : D} (g : d ⟶ d') {x x' : (F.obj d) _⦋0⦌}
    {y y' : (F.obj d') _⦋0⦌} (e : Edge x x') (e' : Edge y y')
    (he : (F.map g).app _ e.edge = e'.edge) (hy : (F.map g).app _ x = y)
    (hy' : (F.map g).app _ x' = y') {κ κ' : K _⦋0⦌} (k : Edge κ κ') :
    (A.map g).toFunctor.map (valueHom (componentMap φ d) (prodEdge e k)) ≫
        transport hφ g hy' κ' =
      transport hφ g hy κ ≫ valueHom (componentMap φ d') (prodEdge e' k) := by
  let σ := ComposableArrows.mk₁ g
  have hid : ∀ {a : D} (u : a ⟶ a) {z : (F.obj a) _⦋0⦌}, u = 𝟙 a →
      (F.map u).app _ z = z := fun u z hu => by
    subst hu
    simp
  have hidE : ∀ {a : D} (u : a ⟶ a) {z z' : (F.obj a) _⦋0⦌} (ez : Edge z z'), u = 𝟙 a →
      (F.map u).app _ ez.edge = ez.edge := fun u z z' ez hu => by
    subst hu
    simp
  have hmid : ∀ {a b : A.obj d'} (u : a ⟶ b) (w : d' ⟶ d'), w = 𝟙 d' →
      HEq ((A.map w).toFunctor.map u) u := fun u w hw => by
    subst hw
    exact map_id_heq u
  let dg := stdEdge (n := 1) (i := 0) (j := 1) (by decide)
  have hc := valueHom_comp (φ 1 σ) (prodCompStruct (Edge.CompStruct.idComp e)
    (prodCompStruct (Edge.CompStruct.compId dg) (Edge.CompStruct.idComp k)))
  have hc' := valueHom_comp (φ 1 σ) (prodCompStruct (Edge.CompStruct.compId e)
    (prodCompStruct (Edge.CompStruct.idComp dg) (Edge.CompStruct.compId k)))
  have he0 := apply_constEdge hφ σ 0 e k e (hidE _ e (σ.map_id _))
  have he1 := apply_constEdge hφ σ 1 e k e' he
  have t0 := apply_edge hφ σ (i := 0) (j := 1) (by decide) x κ (hid _ (σ.map_id _)) hy
  have t1 := apply_edge hφ σ (i := 0) (j := 1) (by decide) x' κ' (hid _ (σ.map_id _)) hy'
  have hlast : ∀ hle : (1 : Fin 2) ≤ Fin.last 1, σ.map (homOfLE hle) = 𝟙 d' :=
    fun _ => σ.map_id _
  have s0 : ∀ (z : (F.obj d) _⦋0⦌) (l : K _⦋0⦌),
      (A.map (σ.map (homOfLE (Fin.le_last (0 : Fin 2))))).toFunctor.obj
          (valueObj (componentMap φ d) (z, l)) =
        valueObj (φ 1 σ) (z, chainVertex 1 0, l) := fun z l => by
    refine ((apply_vertex hφ σ 0 z l).trans ?_).symm
    exact congrArg (fun u => (A.map _).toFunctor.obj (valueObj (componentMap φ d) (u, l)))
      (hid _ (σ.map_id _))
  have s1 : ∀ {z : (F.obj d) _⦋0⦌} {z' : (F.obj d') _⦋0⦌} (l : K _⦋0⦌),
      (F.map g).app _ z = z' →
      valueObj (componentMap φ d') (z', l) = valueObj (φ 1 σ) (z, chainVertex 1 1, l) :=
    fun {z z'} l hz => by
    refine ((apply_vertex hφ σ 1 z l).trans ?_).symm
    change (A.map (𝟙 d')).toFunctor.obj
      (valueObj (componentMap φ d') ((F.map g).app _ z, l)) = _
    rw [hz]
    simp
  refine eq_of_heq ?_
  refine (heq_comp ?_ ?_ ?_ he0.symm ((hmid _ _ (hlast le_rfl)).symm.trans t1.symm)).trans ?_
  rotate_right
  refine (heq_of_eq (hc'.trans hc.symm)).trans ?_
  refine (heq_comp ?_ ?_ ?_ ((hmid _ _ (hlast le_rfl)).symm.trans t0.symm)
    ((hmid _ _ (hlast le_rfl)).symm.trans he1.symm)).symm
  all_goals first | exact s0 _ _ | exact s1 _ hy | exact s1 _ hy'

end CobordismGeneral.NerveFamily
