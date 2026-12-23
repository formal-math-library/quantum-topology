import Canon.HigherCat.Duals.Witnesses.PicardExtension
import Canon.HigherCat.Gamma.Sanity
import Canon.Lemmas.HigherCat.BarGammaMonoidal
import Canon.Lemmas.HigherCat.CutIndex
import Canon.Lemmas.HigherCat.GammaMonoid
import Canon.Lemmas.HigherCat.HoCatLine

/-!
# Picard `∞`-groupoids: the `Γ`-space of a simplicial commutative monoid

A simplicial commutative monoid `N` gives a functor `HigherCat.gammaSpace N` from Segal's
category to spaces: its value at `⟨m⟩` is the simplicial set of `m`-tuples of simplices of `N`.
It is a symmetric monoidal `∞`-groupoid, strictly commutative, whose objects are the vertices
of `N`, whose monoidal product is the addition and whose paths are the edges of `N`. Its bar
construction has the tuples of vertices as simplices of its first direction, with faces that
add adjacent entries.

An object is invertible exactly when its vertex has an inverse up to paths. If every vertex has
an inverse, the `Γ`-space has duals: the 4-simplex `(y, x, y, x)` with `x + y = 0` presents an
adjunction with identities as unit and counit. Conversely a `Γ`-space with duals has only
invertible objects. So the simplicial abelian groups give Picard `∞`-groupoids with duals, and
these may have paths that are not constant: the test object is the nerve of the even and odd
lines with their signs, `HigherCat.lineChains`. The constant simplicial monoids give the
commutative monoids with no paths, `HigherCat.monoidGamma`, which have duals, in every
dimension in which they are regarded, exactly when they are groups.

## Main definitions and statements

* `HigherCat.isAdjointPair_of_triangleOf_eq`: a 4-simplex of a bisimplicial space whose
  triangles coincide in five pairs presents an adjunction with identities as unit and counit.
* `HigherCat.gammaPush_cutIndex`: the faces of the bar construction of a commutative monoid.
* `HigherCat.gammaSpace N`: the `Γ`-space of a simplicial commutative monoid;
  `HigherCat.isSymmetricMonoidal_gammaSpace`.
* `HigherCat.isInvertibleObj_gammaSpace_iff`: the invertible objects.
* `HigherCat.hasDuals_gammaSpace_of_forall_exists_add_eq_zero`,
  `HigherCat.exists_π₀_mk_add_eq_of_hasDuals_gammaSpace`: duals from inverses, and back.
* `HigherCat.hasDuals_gammaSpace_lineChains`, `HigherCat.hasDuals_monoidGamma_iff`: the lines
  and the commutative monoids.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

open NUpleSimplicialSpace

section Strict

variable {Y : SimplicialObject (SimplicialObject SSet.{u})}

/-- The face `d₁` of the edge from `a` to `b` of a simplex is its vertex `a`. -/
theorem δ_one_edgeOf {n : ℕ} (ω : ((Y _⦋n⦌) _⦋0⦌) _⦋0⦌) (a b : Fin (n + 1)) :
    ((Y.δ 1).app (op ⦋0⦌)).app (op ⦋0⦌) (edgeOf Y ω a b) =
      ((Y.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ a).op).app (op ⦋0⦌)).app (op ⦋0⦌) ω := by
  have h : SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.mkOfLe a (a ⊔ b) le_sup_left =
      SimplexCategory.const ⦋0⦌ ⦋n⦌ a := by
    ext i
    fin_cases i
    rfl
  unfold edgeOf
  rw [← h]
  exact map_op_map_op _ _ ω

/-- A 4-simplex `ω` presents an adjunction with identities as unit and counit when its
triangles on `0, 1, 2` and on `2, 3, 4` coincide and the four pairs of triangles that the
whiskerings of the unit and the counit join coincide as well. -/
theorem isAdjunctionCell_of_triangleOf_eq (ω : ((Y _⦋4⦌) _⦋0⦌) _⦋0⦌)
    (hT : triangleOf Y ω 0 1 2 = triangleOf Y ω 2 3 4)
    (hA : triangleOf Y ω 3 3 4 = triangleOf Y ω 1 3 4)
    (hB : triangleOf Y ω 1 2 4 = triangleOf Y ω 1 2 2)
    (hC : triangleOf Y ω 0 1 1 = triangleOf Y ω 0 1 3)
    (hD : triangleOf Y ω 0 2 3 = triangleOf Y ω 2 2 3) :
    AdmitsAdjoints.IsAdjunctionCell Y ω := by
  refine (unitCounitCell_iff_adjunctionArrows ω).2 ?_
  rw [← hT, ← hA, ← hB, ← hC, ← hD]
  have h₃₄ : edgeOf Y ω 3 4 = edgeOf Y ω 1 2 := by
    rw [← δ_zero_triangleOf ω (show (2 : Fin 5) ≤ 3 by decide) (show (3 : Fin 5) ≤ 4 by decide),
      ← hT, δ_zero_triangleOf ω (by decide) (by decide)]
  have h₂₄ : edgeOf Y ω 2 4 = edgeOf Y ω 0 2 := by
    rw [← δ_one_triangleOf ω (show (2 : Fin 5) ≤ 3 by decide) (show (3 : Fin 5) ≤ 4 by decide),
      ← hT, δ_one_triangleOf ω (by decide) (by decide)]
  have h₁₄ : edgeOf Y ω 1 4 = edgeOf Y ω 1 2 := by
    rw [← δ_one_triangleOf ω (show (1 : Fin 5) ≤ 2 by decide) (show (2 : Fin 5) ≤ 4 by decide),
      hB, δ_one_triangleOf ω (by decide) (by decide)]
  have h₀₃ : edgeOf Y ω 0 3 = edgeOf Y ω 0 1 := by
    rw [← δ_one_triangleOf ω (show (0 : Fin 5) ≤ 1 by decide) (show (1 : Fin 5) ≤ 3 by decide),
      ← hC, δ_one_triangleOf ω (by decide) (by decide)]
  have h₃₃ : edgeOf Y ω 3 3 = edgeOf Y ω 1 1 := by
    rw [edgeOf_self ω 3, edgeOf_self ω 1, ← δ_one_edgeOf ω 3 4, ← δ_one_edgeOf ω 1 2, h₃₄]
  refine adjunctionArrows_of_faces Y (triangleOf Y ω 3 3 4) (triangleOf Y ω 1 2 4)
    (triangleOf Y ω 0 1 1) (triangleOf Y ω 0 2 3) (triangleOf Y ω 0 1 2)
    (edgeOf Y ω 3 4) (edgeOf Y ω 1 2) (edgeOf Y ω 0 1) (edgeOf Y ω 2 3) (edgeOf Y ω 1 2)
    (edgeOf Y ω 0 1) (edgeOf Y ω 1 1) (edgeOf Y ω 0 2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact δ_zero_triangleOf ω (by decide) (by decide)
  · exact δ_two_triangleOf ω _ _ _
  · exact δ_two_triangleOf ω _ _ _
  · exact δ_zero_triangleOf ω (by decide) (by decide)
  · rw [δ_zero_triangleOf ω (by decide) (by decide), δ_one_edgeOf, ← edgeOf_self]
  · exact δ_zero_triangleOf ω (by decide) (by decide)
  · rw [δ_two_triangleOf]
    exact h₃₃
  · exact δ_one_triangleOf ω (by decide) (by decide)
  · exact δ_two_triangleOf ω _ _ _
  · rw [δ_zero_triangleOf ω (by decide) (by decide)]
    exact h₂₄
  · rw [δ_one_triangleOf ω (by decide) (by decide)]
    exact h₃₄
  · rw [δ_one_triangleOf ω (by decide) (by decide)]
    exact h₁₄
  · exact δ_zero_triangleOf ω (by decide) (by decide)
  · exact δ_one_triangleOf ω (by decide) (by decide)
  · rw [δ_one_triangleOf ω (by decide) (by decide)]
    exact h₀₃
  · exact δ_two_triangleOf ω _ _ _

/-- A 4-simplex whose triangles coincide as in `isAdjunctionCell_of_triangleOf_eq` makes its
edge from `1` to `2` left adjoint to its edge from `2` to `3`. -/
theorem isAdjointPair_of_triangleOf_eq (ω : ((Y _⦋4⦌) _⦋0⦌) _⦋0⦌)
    (hT : triangleOf Y ω 0 1 2 = triangleOf Y ω 2 3 4)
    (hA : triangleOf Y ω 3 3 4 = triangleOf Y ω 1 3 4)
    (hB : triangleOf Y ω 1 2 4 = triangleOf Y ω 1 2 2)
    (hC : triangleOf Y ω 0 1 1 = triangleOf Y ω 0 1 3)
    (hD : triangleOf Y ω 0 2 3 = triangleOf Y ω 2 2 3) :
    AdmitsAdjoints.IsAdjointPair Y (edgeOf Y ω 1 2) (edgeOf Y ω 2 3) :=
  ⟨ω, isAdjunctionCell_of_triangleOf_eq ω hT hA hB hC hD,
    ⟨HoArrow.id _, HoArrow.isIso_id _, rfl, rfl⟩, ⟨HoArrow.id _, HoArrow.isIso_id _, rfl, rfl⟩⟩

end Strict

section Cut

variable {M : Type u} [AddCommMonoid M]

/-- Along the pointed map induced by a monotone map `θ` of simplices, the push-forward of a
tuple has at `j` the sum of the entries whose index lies between the images of `j` and
`j + 1`: it composes the steps of the tuple between two consecutive vertices. -/
theorem gammaPush_cutIndex {n m : ℕ} (θ : Fin (n + 1) →o Fin (m + 1)) (ω : Fin m → M)
    (j : Fin n) : gammaPush (cutIndex θ) ω j =
      ∑ i : Fin m, if θ j.castSucc < i.succ ∧ i.succ ≤ θ j.succ then ω i else 0 :=
  Finset.sum_congr rfl fun i _ => if_congr (cutIndex_eq_succ_iff θ i.succ j) rfl rfl

/-- Pushing a pair forward along the morphism `⟨2⟩ ⟶ ⟨1⟩` that sends `1` and `2` to `1` adds
its two entries. -/
theorem gammaPush_foldMorphism (q : Fin 2 → M) (j : Fin 1) :
    gammaPush TensorCat.foldMorphism.hom.toFun q j = q 0 + q 1 := by
  obtain rfl : j = 0 := Subsingleton.elim _ _
  simp [gammaPush, Fin.sum_univ_two, TensorCat.foldMorphism]

/-- Pushing the empty tuple forward along the morphism `⟨0⟩ ⟶ ⟨1⟩` gives zero. -/
theorem gammaPush_unitMorphism (q : Fin 0 → M) (j : Fin 1) :
    gammaPush TensorCat.unitMorphism.hom.toFun q j = 0 := by
  simp [gammaPush]

end Cut

section Model

variable (N : SimplexCategoryᵒᵖ ⥤ AddCommMonCat.{u})

/-- Segal's `Γ`-space of a simplicial commutative monoid `N`: its value at `⟨m⟩` is the
simplicial set of `m`-tuples of simplices of `N`, and a map of pointed sets acts by summing over
its fibres. -/
def gammaSpace : SegalGamma ⥤ NUpleSimplicialSpace.{u} 0 :=
  (N ⋙ gammaSet).flip ⋙ Functor.const _

/-- A tuple of vertices of `N`, as a simplex of the first direction of the bar construction of
the `Γ`-space of `N`. -/
def gammaSpace.simplex {a : ℕ} (ω : Fin a → N.obj (op ⦋0⦌)) :
    ((((deloopingSpace (gammaSpace N)).cells 1) _⦋a⦌) _⦋0⦌) _⦋0⦌ :=
  ω

variable {N}

/-- The triangle on the vertices `a ≤ b ≤ c` of a tuple, a simplex of the bar construction, is
the push-forward of the tuple along the pointed map of the inclusion of the three vertices: the
pair of the sums of the entries between `a` and `b` and between `b` and `c`. -/
theorem gammaSpace.triangleOf_simplex {n : ℕ} (ω : Fin n → N.obj (op ⦋0⦌))
    (a b c : Fin (n + 1)) :
    triangleOf ((deloopingSpace (gammaSpace N)).cells 1) (gammaSpace.simplex N ω) a b c =
      gammaSpace.simplex N (gammaPush (cutIndex (SimplexCategory.mkOfLeComp a (a ⊔ b) (a ⊔ b ⊔ c)
        le_sup_left le_sup_left).toOrderHom) ω) :=
  rfl

/-- The edge from the vertex `a` to the vertex `b` of a tuple is the push-forward of the tuple
along the pointed map of the inclusion of the two vertices: the sum of the entries between `a`
and `b`. -/
theorem gammaSpace.edgeOf_simplex {n : ℕ} (ω : Fin n → N.obj (op ⦋0⦌)) (a b : Fin (n + 1)) :
    edgeOf ((deloopingSpace (gammaSpace N)).cells 1) (gammaSpace.simplex N ω) a b =
      gammaSpace.simplex N (gammaPush (cutIndex (SimplexCategory.mkOfLe a (a ⊔ b)
        le_sup_left).toOrderHom) ω) :=
  rfl

/-- In the bar construction of the `Γ`-space of a simplicial commutative monoid, the
1-morphism of a vertex `x` is left adjoint to the 1-morphism of a vertex `y` with `x + y = 0`,
with identities as unit and counit: the 4-simplex is the tuple `(y, x, y, x)`. -/
theorem gammaSpace.isAdjointPair_simplex (x y : N.obj (op ⦋0⦌)) (h : x + y = 0) :
    AdmitsAdjoints.IsAdjointPair ((deloopingSpace (gammaSpace N)).cells 1)
      (gammaSpace.simplex N ![x]) (gammaSpace.simplex N ![y]) := by
  have h' : y + x = 0 := (add_comm y x).trans h
  have key := isAdjointPair_of_triangleOf_eq (Y := (deloopingSpace (gammaSpace N)).cells 1)
    (gammaSpace.simplex N ![y, x, y, x])
    (by
      rw [gammaSpace.triangleOf_simplex, gammaSpace.triangleOf_simplex]
      refine congrArg (gammaSpace.simplex N) (funext fun j => ?_)
      rw [gammaPush_cutIndex, gammaPush_cutIndex]
      fin_cases j <;> simp [Fin.sum_univ_four, SimplexCategory.mkOfLeComp])
    (by
      rw [gammaSpace.triangleOf_simplex, gammaSpace.triangleOf_simplex]
      refine congrArg (gammaSpace.simplex N) (funext fun j => ?_)
      rw [gammaPush_cutIndex, gammaPush_cutIndex]
      fin_cases j <;> simp [Fin.sum_univ_four, SimplexCategory.mkOfLeComp, h])
    (by
      rw [gammaSpace.triangleOf_simplex, gammaSpace.triangleOf_simplex]
      refine congrArg (gammaSpace.simplex N) (funext fun j => ?_)
      rw [gammaPush_cutIndex, gammaPush_cutIndex]
      fin_cases j <;> simp [Fin.sum_univ_four, SimplexCategory.mkOfLeComp, h'])
    (by
      rw [gammaSpace.triangleOf_simplex, gammaSpace.triangleOf_simplex]
      refine congrArg (gammaSpace.simplex N) (funext fun j => ?_)
      rw [gammaPush_cutIndex, gammaPush_cutIndex]
      fin_cases j <;> simp [Fin.sum_univ_four, SimplexCategory.mkOfLeComp, h])
    (by
      rw [gammaSpace.triangleOf_simplex, gammaSpace.triangleOf_simplex]
      refine congrArg (gammaSpace.simplex N) (funext fun j => ?_)
      rw [gammaPush_cutIndex, gammaPush_cutIndex]
      fin_cases j <;> simp [Fin.sum_univ_four, SimplexCategory.mkOfLeComp, h'])
  have e₁₂ : edgeOf ((deloopingSpace (gammaSpace N)).cells 1)
      (gammaSpace.simplex N ![y, x, y, x]) 1 2 = gammaSpace.simplex N ![x] := by
    rw [gammaSpace.edgeOf_simplex]
    refine congrArg (gammaSpace.simplex N) (funext fun j => ?_)
    rw [gammaPush_cutIndex]
    fin_cases j
    simp [Fin.sum_univ_four, SimplexCategory.mkOfLe]
  have e₂₃ : edgeOf ((deloopingSpace (gammaSpace N)).cells 1)
      (gammaSpace.simplex N ![y, x, y, x]) 2 3 = gammaSpace.simplex N ![y] := by
    rw [gammaSpace.edgeOf_simplex]
    refine congrArg (gammaSpace.simplex N) (funext fun j => ?_)
    rw [gammaPush_cutIndex]
    fin_cases j
    simp [Fin.sum_univ_four, SimplexCategory.mkOfLe]
  rwa [e₁₂, e₂₃] at key

variable (N)

/-- The `Γ`-space of a simplicial commutative monoid whose vertices all have an inverse for the
addition has duals: the dual of a vertex is its inverse, with identities as unit and counit. -/
theorem hasDuals_gammaSpace_of_forall_exists_add_eq_zero
    (h : ∀ x : N.obj (op ⦋0⦌), ∃ y : N.obj (op ⦋0⦌), x + y = 0) : HasDuals (gammaSpace N) := by
  refine ⟨fun f => ?_, hasAdjoints_of_le_one _ (Nat.zero_le 1)⟩
  obtain ⟨y, hy⟩ := h ((show Fin 1 → N.obj (op ⦋0⦌) from f) 0)
  have hf : f = gammaSpace.simplex N ![(show Fin 1 → N.obj (op ⦋0⦌) from f) 0] := by
    change (show Fin 1 → N.obj (op ⦋0⦌) from f) = ![(show Fin 1 → N.obj (op ⦋0⦌) from f) 0]
    funext j
    fin_cases j
    rfl
  rw [hf]
  exact ⟨⟨_, gammaSpace.isAdjointPair_simplex y _ ((add_comm _ _).trans hy)⟩,
    ⟨_, gammaSpace.isAdjointPair_simplex _ y hy⟩⟩

open Limits in
/-- The simplicial set of `m`-tuples of simplices of `N`, with the maps picking the entries, is
a product of `m` copies of the simplicial set of 1-tuples. -/
def gammaSpace.tuplesIsLimit (m : ℕ) :
    IsLimit (Fan.mk ((N ⋙ gammaSet).flip.obj (m : ℕ)) fun β : Fin m =>
      (N ⋙ gammaSet).flip.map (SegalGamma.segalMorphism m β)) :=
  Fan.IsLimit.mk _
    (fun s =>
      { app := fun k => ↾fun x β => (s.proj β).app k x 0
        naturality := fun k l f => by
          ext x
          funext β
          exact congrFun (congrArg (fun φ => φ x) ((s.proj β).naturality f)) 0 })
    (fun s β => by
      ext k x
      funext j
      obtain rfl : j = 0 := Subsingleton.elim _ _
      exact gammaPush_segalMorphism m β _ 0)
    (fun s φ hφ => by
      ext k x
      funext β
      have h1 := congrFun (congrArg (fun ψ : s.pt ⟶ (N ⋙ gammaSet).flip.obj (1 : ℕ) => ψ.app k x)
        (hφ β)) 0
      exact (gammaPush_segalMorphism m β _ 0).symm.trans h1)

open Limits in
/-- The `Γ`-space of a simplicial commutative monoid is symmetric monoidal: its Segal maps are
isomorphisms, an `m`-tuple being determined by its entries. -/
theorem isSymmetricMonoidal_gammaSpace : IsSymmetricMonoidal (gammaSpace N) := by
  refine ⟨fun m => ⟨fun i => i.elim0, fun i => i.elim0⟩, fun m k => ?_⟩
  have e : (Pi.lift fun β : Fin m =>
      ((gammaSpace N).map (SegalGamma.segalMorphism m β)).app k) =
      ((gammaSpace.tuplesIsLimit N m).conePointUniqueUpToIso (limit.isLimit _)).hom := by
    apply Limits.Pi.hom_ext
    intro β
    rw [Pi.lift_π]
    erw [IsLimit.conePointUniqueUpToIso_hom_comp]
    rfl
  rw [e]
  exact @isWeakEquivalence_of_isIso _ _ _ (Iso.isIso_hom _)

/-- The object of the `Γ`-space of `N` given by a vertex of `N`. -/
def gammaSpace.object (x : N.obj (op ⦋0⦌)) : ((gammaSpace N).obj (1 : ℕ)).Obj :=
  (fun _ => x : Fin 1 → N.obj (op ⦋0⦌))

/-- The vertex of `N` that an object of the `Γ`-space of `N` is. -/
def gammaSpace.vertex (a : ((gammaSpace N).obj (1 : ℕ)).Obj) : N.obj (op ⦋0⦌) :=
  (show Fin 1 → N.obj (op ⦋0⦌) from a) 0

/-- The vertex of the object of a vertex `x` is `x`. -/
theorem gammaSpace.vertex_object (x : N.obj (op ⦋0⦌)) :
    gammaSpace.vertex N (gammaSpace.object N x) = x :=
  rfl

/-- Every object of the `Γ`-space of `N` is the object of its vertex. -/
theorem gammaSpace.object_vertex (a : ((gammaSpace N).obj (1 : ℕ)).Obj) :
    gammaSpace.object N (gammaSpace.vertex N a) = a := by
  change (fun _ => (show Fin 1 → N.obj (op ⦋0⦌) from a) 0) = (show Fin 1 → N.obj (op ⦋0⦌) from a)
  funext j
  fin_cases j
  rfl

/-- The simplicial set of 1-tuples of simplices of `N` is the simplicial set underlying `N`:
the map taking the entry. -/
def gammaSpace.entryIso :
    (N ⋙ gammaSet).flip.obj (1 : ℕ) ≅ N ⋙ forget AddCommMonCat.{u} :=
  NatIso.ofComponents (fun l =>
    { hom := ↾fun a => a 0
      inv := ↾fun x _ => x
      hom_inv_id := by
        ext a
        funext j
        fin_cases j
        rfl
      inv_hom_id := rfl })
    (fun f => rfl)

/-- Two objects of the `Γ`-space of `N` are equivalent exactly when their vertices lie in the
same path component of `N`. -/
theorem gammaSpace.isEquivalentObj_iff (a b : ((gammaSpace N).obj (1 : ℕ)).Obj) :
    IsEquivalentObj ((gammaSpace N).obj (1 : ℕ)) a b ↔
      SSet.π₀.mk (X := N ⋙ forget AddCommMonCat.{u}) (gammaSpace.vertex N a) =
        SSet.π₀.mk (gammaSpace.vertex N b) := by
  constructor
  · intro h
    exact congrArg (SSet.mapπ₀ (gammaSpace.entryIso N).hom) h
  · intro h
    have h' := congrArg (SSet.mapπ₀ (gammaSpace.entryIso N).inv) h
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h'
    have ha := gammaSpace.object_vertex N a
    have hb := gammaSpace.object_vertex N b
    exact (congrArg SSet.π₀.mk ha).symm.trans (h'.trans (congrArg SSet.π₀.mk hb))

/-- The translation of the simplicial set underlying a simplicial commutative monoid `N` by a
vertex `c`: a simplex `z` goes to the sum of `z` and the degenerate simplex on `c`. -/
def gammaSpace.translation (c : N.obj (op ⦋0⦌)) :
    N ⋙ forget AddCommMonCat.{u} ⟶ N ⋙ forget AddCommMonCat.{u} where
  app l := ↾fun z : N.obj l => z + (N.map (SimplexCategory.const l.unop ⦋0⦌ 0).op).hom c
  naturality l l' θ := by
    ext z
    have h : (SimplexCategory.const l.unop ⦋0⦌ 0).op ≫ θ =
        (SimplexCategory.const l'.unop ⦋0⦌ 0).op :=
      Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)
    change (N.map θ).hom (show N.obj l from z) +
        (N.map (SimplexCategory.const l'.unop ⦋0⦌ 0).op).hom c =
      (N.map θ).hom ((show N.obj l from z) +
        (N.map (SimplexCategory.const l.unop ⦋0⦌ 0).op).hom c)
    rw [map_add, ← h, N.map_comp]
    rfl

/-- On vertices the translation by `c` adds `c`. -/
theorem gammaSpace.translation_app_zero (c z : N.obj (op ⦋0⦌)) :
    (gammaSpace.translation N c).app (op ⦋0⦌) z = z + c := by
  have h : (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op = 𝟙 (op ⦋0⦌) :=
    Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)
  change z + (N.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op).hom c = z + c
  rw [h, N.map_id]
  rfl

/-- Adding a vertex preserves path components. -/
theorem gammaSpace.π₀_mk_add_right {a b : N.obj (op ⦋0⦌)}
    (h : SSet.π₀.mk (X := N ⋙ forget AddCommMonCat.{u}) a = SSet.π₀.mk b) (c : N.obj (op ⦋0⦌)) :
    SSet.π₀.mk (X := N ⋙ forget AddCommMonCat.{u}) (a + c) = SSet.π₀.mk (b + c) := by
  have h' := congrArg (SSet.mapπ₀ (gammaSpace.translation N c)) h
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, gammaSpace.translation_app_zero,
    gammaSpace.translation_app_zero] at h'
  exact h'

/-- An object of the `Γ`-space of a simplicial commutative monoid `N` is invertible exactly
when its vertex has an inverse up to paths: a vertex `y` such that `x + y` lies in the path
component of `0`. -/
theorem isInvertibleObj_gammaSpace_iff (x : N.obj (op ⦋0⦌)) :
    IsInvertibleObj (gammaSpace N) (gammaSpace.object N x) ↔
      ∃ y : N.obj (op ⦋0⦌),
        SSet.π₀.mk (X := N ⋙ forget AddCommMonCat.{u}) (x + y) = SSet.π₀.mk 0 := by
  constructor
  · rintro ⟨y, p, e, h0, -, hf⟩
    rw [gammaSpace.isEquivalentObj_iff] at h0 hf
    have p0 : gammaSpace.vertex N (objMap ((gammaSpace N).map (SegalGamma.segalMorphism 2 0)) p) =
        (show Fin 2 → N.obj (op ⦋0⦌) from p) 0 :=
      gammaPush_segalMorphism 2 0 _ 0
    have pf : gammaSpace.vertex N (objMap ((gammaSpace N).map TensorCat.foldMorphism) p) =
        (show Fin 2 → N.obj (op ⦋0⦌) from p) 0 + (show Fin 2 → N.obj (op ⦋0⦌) from p) 1 :=
      gammaPush_foldMorphism (show Fin 2 → N.obj (op ⦋0⦌) from p) 0
    have pe : gammaSpace.vertex N (objMap ((gammaSpace N).map TensorCat.unitMorphism) e) = 0 :=
      gammaPush_unitMorphism (show Fin 0 → N.obj (op ⦋0⦌) from e) 0
    rw [p0, gammaSpace.vertex_object] at h0
    rw [pf, pe] at hf
    exact ⟨_, (gammaSpace.π₀_mk_add_right N h0.symm _).trans hf⟩
  · rintro ⟨y, hy⟩
    refine ⟨gammaSpace.object N y, (![x, y] : Fin 2 → N.obj (op ⦋0⦌)),
      (fun i => i.elim0 : Fin 0 → N.obj (op ⦋0⦌)), ?_, ?_, ?_⟩
    · rw [gammaSpace.isEquivalentObj_iff]
      exact congrArg SSet.π₀.mk (gammaPush_segalMorphism 2 0 _ 0)
    · rw [gammaSpace.isEquivalentObj_iff]
      exact congrArg SSet.π₀.mk (gammaPush_segalMorphism 2 1 _ 0)
    · rw [gammaSpace.isEquivalentObj_iff]
      have pf : gammaSpace.vertex N (objMap ((gammaSpace N).map TensorCat.foldMorphism)
          (![x, y] : Fin 2 → N.obj (op ⦋0⦌))) = x + y :=
        gammaPush_foldMorphism _ 0
      have pe : gammaSpace.vertex N (objMap ((gammaSpace N).map TensorCat.unitMorphism)
          (fun i => i.elim0 : Fin 0 → N.obj (op ⦋0⦌))) = 0 :=
        gammaPush_unitMorphism (fun i => i.elim0 : Fin 0 → N.obj (op ⦋0⦌)) 0
      rw [pf, pe]
      exact hy

/-- If the `Γ`-space of a simplicial commutative monoid `N` has duals, then every vertex of `N`
has an inverse up to paths: the path components of `N` form a group. -/
theorem exists_π₀_mk_add_eq_of_hasDuals_gammaSpace (h : HasDuals (gammaSpace N))
    (x : N.obj (op ⦋0⦌)) :
    ∃ y : N.obj (op ⦋0⦌),
      SSet.π₀.mk (X := N ⋙ forget AddCommMonCat.{u}) (x + y) = SSet.π₀.mk 0 :=
  (isInvertibleObj_gammaSpace_iff N x).1 (isInvertibleObj_of_hasDuals _ h _)

end Model

section Examples

/-- The `Γ`-space of the simplicial commutative monoid of the even and odd lines has duals:
every line is its own inverse. -/
theorem hasDuals_gammaSpace_lineChains : HasDuals (gammaSpace lineChains) :=
  hasDuals_gammaSpace_of_forall_exists_add_eq_zero _ fun x =>
    ⟨x, Prod.ext (CharTwo.add_self_eq_zero _)
      ((signCocycles.eq_zero _).trans (signCocycles.eq_zero _).symm)⟩

/-- The values of the `Γ`-space of the lines are the simplicial sets of tuples of the nerve of
the lines, as spaces: the same simplicial sets whose simplicial spaces with discrete levels are
the values of `lineGamma`, in which the sign `1` is an automorphism of each line other than the
identity. -/
theorem gammaSpace_lineChains_obj (m : ℕ) :
    (gammaSpace lineChains).obj m = (Functor.const _).obj (lineTuples m) :=
  rfl

/-- Every object of the `Γ`-space of the lines is invertible: with its symmetric monoidal
structure `isSymmetricMonoidal_gammaSpace` it is a Picard `∞`-groupoid. -/
theorem isInvertibleObj_gammaSpace_lineChains (a : ((gammaSpace lineChains).obj (1 : ℕ)).Obj) :
    IsInvertibleObj (gammaSpace lineChains) a :=
  isInvertibleObj_of_hasDuals _ hasDuals_gammaSpace_lineChains a

/-- The Picard `∞`-groupoid of the lines has duals when it is regarded as an
`(∞, k)`-category, for every `k`. -/
theorem hasDuals_gammaSpace_lineChains_comp_iteratedExtensionFunctor (k : ℕ) :
    HasDuals (gammaSpace lineChains ⋙ iteratedExtensionFunctor 0 k) :=
  (hasDuals_comp_iteratedExtensionFunctor_zero_iff _ k).2 hasDuals_gammaSpace_lineChains

variable (M : Type u) [AddCommMonoid M]

/-- The `Γ`-object of a commutative monoid `M` with values in discrete spaces is the `Γ`-space
of the constant simplicial commutative monoid on `M`. -/
theorem monoidGamma_zero_eq_gammaSpace :
    monoidGamma 0 M = gammaSpace ((Functor.const _).obj (AddCommMonCat.of M)) :=
  rfl

/-- In the constant simplicial commutative monoid on `M`, two vertices in the same path
component are equal. -/
theorem eq_of_π₀_mk_const_eq {a b : M}
    (h : SSet.π₀.mk (X := (Functor.const SimplexCategoryᵒᵖ).obj (AddCommMonCat.of M) ⋙
      forget AddCommMonCat.{u}) a = SSet.π₀.mk b) : a = b :=
  congrArg (SSet.π₀.lift (X := (Functor.const SimplexCategoryᵒᵖ).obj (AddCommMonCat.of M) ⋙
    forget AddCommMonCat.{u}) (fun x : M => x) fun _ _ e => e.src_eq.symm.trans e.tgt_eq) h

/-- A commutative monoid `M`, as a symmetric monoidal `∞`-groupoid with the elements of `M` as
objects and no paths between different elements, has duals exactly when every element has an
inverse: when `M` is a group. -/
theorem hasDuals_monoidGamma_zero_iff :
    HasDuals (monoidGamma 0 M) ↔ ∀ x : M, IsAddUnit x := by
  constructor
  · intro h x
    obtain ⟨y, hy⟩ := exists_π₀_mk_add_eq_of_hasDuals_gammaSpace
      ((Functor.const _).obj (AddCommMonCat.of M)) h x
    exact IsAddUnit.of_add_eq_zero y (eq_of_π₀_mk_const_eq M hy)
  · intro h
    exact hasDuals_gammaSpace_of_forall_exists_add_eq_zero
      ((Functor.const _).obj (AddCommMonCat.of M)) fun x => (h x).exists_neg

/-- The `Γ`-object of a commutative monoid that is constant in `n + 1` directions is the one
that is constant in `n` directions, regarded one dimension higher. -/
theorem monoidGamma_succ (n : ℕ) :
    monoidGamma (n + 1) M = monoidGamma n M ⋙ extensionFunctor n :=
  rfl

/-- A commutative monoid `M`, as a symmetric monoidal `(∞, n)`-category with the elements of `M`
as objects and only identity morphisms, has duals exactly when `M` is a group, for every `n`: an
abelian group is a Picard `∞`-groupoid and has duals in every dimension in which it is
regarded. -/
theorem hasDuals_monoidGamma_iff (n : ℕ) :
    HasDuals (monoidGamma n M) ↔ ∀ x : M, IsAddUnit x := by
  induction n with
  | zero => exact hasDuals_monoidGamma_zero_iff M
  | succ n ih =>
    rw [monoidGamma_succ, hasDuals_comp_extensionFunctor_iff, ih]
    exact and_iff_left (admitsAdjoints_const n _)

/-- The integers under addition, with only identity morphisms, have duals in every dimension. -/
theorem hasDuals_monoidGamma_int (n : ℕ) : HasDuals (monoidGamma n ℤ) :=
  (hasDuals_monoidGamma_iff ℤ n).2 fun x => AddGroup.isAddUnit x

/-- The natural numbers under addition, with only identity morphisms, do not have duals, in any
dimension: the object `1` has no dual. -/
theorem not_hasDuals_monoidGamma_nat (n : ℕ) : ¬ HasDuals (monoidGamma n ℕ) := fun h => by
  obtain ⟨y, hy⟩ := ((hasDuals_monoidGamma_iff ℕ n).1 h 1).exists_neg
  omega

end Examples

end HigherCat
