import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.PathHom
import Canon.HigherCat.CompleteSegalSpace
import Canon.Lemmas.HigherCat.EmbeddingFibre
import Canon.Lemmas.HigherCat.ToInvSpace

/-!
# Isomorphisms realised by paths

In a complete Segal space every isomorphism of the homotopy category is the morphism of a path
of objects, and this path may be taken in any space equivalent to the space of objects.

## Main results

* `CobordismLow.DimensionOne.exists_pathHom_eq`: isomorphisms come from paths.
* `CobordismLow.DimensionOne.exists_pathHom_lift`: the path lifts along a weak equivalence.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace

namespace CobordismLow.DimensionOne

variable {X : NUpleSimplicialSpace.{0} 1}

variable [SSet.KanComplex (X.zeroSlice _⦋1⦌)]
  [SSet.KanComplex (X.zeroSlice _⦋0⦌ ⊗ X.zeroSlice _⦋0⦌)]
  [SSet.KanComplex (X.zeroSlice _⦋2⦌)]
  [SSet.KanComplex (X.zeroSlice _⦋0⦌ ⊗ (X.zeroSlice _⦋0⦌ ⊗ X.zeroSlice _⦋0⦌))]

/-- The morphism of a path has an inverse that is the morphism of a path. -/
theorem exists_pathHom_inv (hX : IsSegalSpace X.zeroSlice) {x y : X.Obj}
    (p : Δ[1] ⟶ X.zeroSlice _⦋0⦌) (h₀ : intervalVertex 0 ≫ p = SSet.const (X.objZero x))
    (h₁ : intervalVertex 1 ≫ p = SSet.const (X.objZero y)) :
    ∃ (q : Δ[1] ⟶ X.zeroSlice _⦋0⦌) (k₀ : intervalVertex 0 ≫ q = SSet.const (X.objZero y))
      (k₁ : intervalVertex 1 ≫ q = SSet.const (X.objZero x)),
      pathHom p h₀ h₁ ≫ pathHom q k₀ k₁ = 𝟙 _ ∧ pathHom q k₀ k₁ ≫ pathHom p h₀ h₁ = 𝟙 _ := by
  obtain ⟨q, k₀, k₁, hq⟩ := exists_pathHom_comp_eq_id hX p h₀ h₁
  obtain ⟨r, l₀, l₁, hr⟩ := exists_pathHom_comp_eq_id hX q k₀ k₁
  refine ⟨q, k₀, k₁, hq, ?_⟩
  have e : pathHom r l₀ l₁ = pathHom p h₀ h₁ := by
    rw [← Category.id_comp (pathHom r l₀ l₁), ← hq, Category.assoc, hr, Category.comp_id]
  exact e ▸ hr

/-- A composite of morphisms of paths is the morphism of a path. -/
theorem exists_pathHom_comp (hX : IsSegalSpace X.zeroSlice) {x y z : X.Obj}
    (p q : Δ[1] ⟶ X.zeroSlice _⦋0⦌)
    (hp₀ : intervalVertex 0 ≫ p = SSet.const (X.objZero x))
    (hp₁ : intervalVertex 1 ≫ p = SSet.const (X.objZero y))
    (hq₀ : intervalVertex 0 ≫ q = SSet.const (X.objZero y))
    (hq₁ : intervalVertex 1 ≫ q = SSet.const (X.objZero z)) :
    ∃ (r : Δ[1] ⟶ X.zeroSlice _⦋0⦌) (hr₀ : intervalVertex 0 ≫ r = SSet.const (X.objZero x))
      (hr₁ : intervalVertex 1 ≫ r = SSet.const (X.objZero z)),
      pathHom r hr₀ hr₁ = pathHom p hp₀ hp₁ ≫ pathHom q hq₀ hq₁ := by
  have := hX.1 0
  let f : ∀ (j : Fin 3) (_ : j ≠ 1), Δ[1] ⟶ X.zeroSlice _⦋0⦌ := fun j _ => if j = 0 then q else p
  have hf : SSet.horn.IsCompatible f := by
    rw [SSet.horn.isCompatible_iff]
    intro j k hj hk hjk
    fin_cases j <;> fin_cases k <;> simp at hj hk hjk
    change SSet.stdSimplex.δ 1 ≫ q = SSet.stdSimplex.δ 0 ≫ p
    rw [SSet.stdSimplex.δ_one_eq_const, SSet.stdSimplex.δ_zero_eq_const]
    exact hq₀.trans hp₁.symm
  obtain ⟨T, hT⟩ := hf.exists_lift_of_kanComplex
  have t₀ : SSet.stdSimplex.δ 0 ≫ T = q := hT 0 (by decide)
  have t₂ : SSet.stdSimplex.δ 2 ≫ T = p := hT 2 (by decide)
  have r₀ : intervalVertex 0 ≫ SSet.stdSimplex.δ 1 ≫ T = SSet.const (X.objZero x) := by
    rw [← hp₀, ← t₂]
    have := SSet.stdSimplex.{0}.δ_comp_δ (n := 0) (i := 1) (j := 1) (by decide)
    rw [intervalVertex, ← SSet.stdSimplex.δ_one_eq_const]
    exact ((reassoc_of% this) T).symm
  have r₁ : intervalVertex 1 ≫ SSet.stdSimplex.δ 1 ≫ T = SSet.const (X.objZero z) := by
    rw [← hq₁, ← t₀]
    have := SSet.stdSimplex.{0}.δ_comp_δ (n := 0) (i := 0) (j := 0) (by decide)
    rw [intervalVertex, ← SSet.stdSimplex.δ_zero_eq_const]
    exact ((reassoc_of% this) T)
  exact ⟨_, r₀, r₁, (pathHom_comp hX T p q _ t₂ t₀ rfl hp₀ hp₁ hq₀ hq₁ r₀ r₁).symm⟩

/-- In a complete Segal space every isomorphism is the morphism of a path of objects. -/
theorem exists_pathHom_eq (hX : IsCompleteSegalSpace X.zeroSlice) {x y : X.Obj}
    (φ : hoCat.mk x ⟶ hoCat.mk y) [IsIso φ] :
    ∃ (r : Δ[1] ⟶ X.zeroSlice _⦋0⦌) (h₀ : intervalVertex 0 ≫ r = SSet.const (X.objZero x))
      (h₁ : intervalVertex 1 ≫ r = SSet.const (X.objZero y)), pathHom r h₀ h₁ = φ := by
  let V := X.zeroSlice
  obtain ⟨c, hc⟩ := (classHom_bijective hX.1 x y).2 φ
  obtain ⟨d, hd⟩ := (classHom_bijective hX.1 y x).2 (inv φ)
  obtain ⟨t, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨e, P, Q, hP₀, hP₁, hQ₀, hQ₁, ht⟩ :=
    mapSpace.exists_eq_pathPoint V (SSet.yonedaEquiv.symm t)
  obtain rfl : t = SSet.yonedaEquiv (mapSpace.pathPoint V e P Q hP₀ hP₁ hQ₀ hQ₁) :=
    SSet.yonedaEquiv.symm_apply_eq.1 ht
  -- the underlying edge is invertible
  have comp : ∀ {a b : X.Obj} (u : SSet.π₀ (mapSpace V (X.objZero a) (X.objZero b)))
      (v : SSet.π₀ (mapSpace V (X.objZero b) (X.objZero a))),
      classHom u ≫ classHom v = 𝟙 _ →
        IsComposite V u v (SSet.π₀.mk (mapSpace.idPoint V (X.objZero a))) := by
    intro a b u v h
    obtain ⟨w, hw, -⟩ := SegalComposition.existsUnique hX.1 u v
    obtain rfl := (classHom_bijective hX.1 a a).1
      ((classHom_comp hw).symm.trans (h.trans (classHom_idPoint a).symm))
    exact hw
  have he : IsInvertible V e := (isInvertible_iff_pathPoint V hX.1.1 e P Q hP₀ hP₁ hQ₀ hQ₁).2
    ⟨⟨d, comp _ d (by rw [hc, hd, IsIso.hom_inv_id])⟩,
      ⟨d, comp d _ (by rw [hc, hd, IsIso.inv_hom_id])⟩⟩
  have hmem : e ∈ (invSpace V).obj (op ⦋0⦌) := fun i => by
    rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ i = 𝟙 _ from Subsingleton.elim _ _]
    simpa using he
  -- it is joined to a degenerate edge
  have := kanComplex_invSpace hX.1.1
  have := hX.1.1 0
  have := hX.1.1 1
  obtain ⟨z', hz'⟩ := hX.2.bijective_mapπ₀.2
    (SSet.π₀.mk (⟨e, hmem⟩ : (invSpace V : SSet.{0}) _⦋0⦌))
  obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective z'
  obtain ⟨w, rfl⟩ := objZero_surjective _ z
  rw [SSet.mapπ₀_mk] at hz'
  obtain ⟨E⟩ := nonempty_edge_of_π₀_mk_eq _ hz'
  have hσ₀ : intervalVertex 0 ≫ SSet.yonedaEquiv.symm E.edge ≫ (invSpace V).ι =
      SSet.const ((V.σ 0).app (op ⦋0⦌) (X.objZero w)) := by
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (invSpace V).ι)
      (intervalVertex_zero_comp_edge E))).trans (SSet.const_comp _ _)
  have hσ₁ : intervalVertex 1 ≫ SSet.yonedaEquiv.symm E.edge ≫ (invSpace V).ι = SSet.const e := by
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (invSpace V).ι)
      (intervalVertex_one_comp_edge E))).trans (SSet.const_comp _ _)
  generalize SSet.yonedaEquiv.symm E.edge ≫ (invSpace V).ι = σ at hσ₀ hσ₁
  obtain ⟨x', hx'⟩ := objZero_surjective _ (edgeSource V e)
  obtain ⟨y', hy'⟩ := objZero_surjective _ (edgeTarget V e)
  rw [← hx'] at hP₀
  rw [← hy'] at hQ₀
  have a₀ := (Bridge.intervalVertex_comp_vertex V σ 0 0 hσ₀).trans
    (congrArg SSet.const (mapSpace.edgeSource_σ V _))
  have a₁ := (Bridge.intervalVertex_comp_vertex V σ 1 0 hσ₁).trans (congrArg SSet.const hx'.symm)
  have b₀ := (Bridge.intervalVertex_comp_vertex V σ 0 1 hσ₀).trans
    (congrArg SSet.const (mapSpace.edgeTarget_σ V _))
  have b₁ := (Bridge.intervalVertex_comp_vertex V σ 1 1 hσ₁).trans (congrArg SSet.const hy'.symm)
  have square := homOfEdge_comp_pathHom hX.1 σ hσ₀ hσ₁ (mapSpace.edgeSource_σ V _)
    (mapSpace.edgeTarget_σ V _) hx'.symm hy'.symm _ _ rfl rfl a₀ a₁ b₀ b₁
  rw [hoCat.homOfEdge_σ, Category.id_comp] at square
  have conj := pathHom_comp_classHom hX.1 P Q hP₀ hP₁ hQ₀ hQ₁
    (SSet.π₀.mk (mapSpace.point V e hx'.symm hy'.symm))
  rw [HoPoint.pathEquiv_mk_point_eq e hx'.symm hy'.symm P Q hP₀ hP₁ hQ₀ hQ₁] at conj
  rw [hc, classHom_mk_point] at conj
  obtain ⟨P', p₀, p₁, -, hP'⟩ := exists_pathHom_inv hX.1 P hP₀ hP₁
  obtain ⟨S, s₀, s₁, -, hS⟩ := exists_pathHom_inv hX.1 _ a₀ a₁
  obtain ⟨R, r₀, r₁, hR⟩ := exists_pathHom_comp hX.1 _ _ p₀ p₁ s₀ s₁
  obtain ⟨R', r₀', r₁', hR'⟩ := exists_pathHom_comp hX.1 _ _ b₀ b₁ hQ₀ hQ₁
  obtain ⟨r, l₀, l₁, hr⟩ := exists_pathHom_comp hX.1 _ _ r₀ r₁ r₀' r₁'
  refine ⟨r, l₀, l₁, ?_⟩
  rw [hr, hR, hR', square]
  simp only [Category.assoc]
  rw [reassoc_of% hS, ← conj, reassoc_of% hP']

/-- A degeneracy collapsing the other edge restricts to the identity. -/
theorem stdSimplex_δ_comp_map_σ_eq_id (i : Fin 3) (j : Fin 2)
    (h : ∀ c : Fin 2, j.predAbove (i.succAbove c) = c) :
    SSet.stdSimplex.δ i ≫ SSet.stdSimplex.map (SimplexCategory.σ j) =
      𝟙 (Δ[1] : SSet.{0}) := by
  have e : SimplexCategory.δ i ≫ SimplexCategory.σ j = 𝟙 _ :=
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext h))
  exact (SSet.stdSimplex.map_comp (SimplexCategory.δ i) (SimplexCategory.σ j)).symm.trans
    ((congrArg SSet.stdSimplex.map e).trans (SSet.stdSimplex.map_id _))

/-- A degeneracy collapses its edge to a vertex. -/
theorem stdSimplex_δ_comp_map_σ_eq_const (i : Fin 3) (j v : Fin 2)
    (h : ∀ c : Fin 2, j.predAbove (i.succAbove c) = v) :
    SSet.stdSimplex.δ i ≫ SSet.stdSimplex.map (SimplexCategory.σ j) =
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm v) : (Δ[1] : SSet.{0}) ⟶ Δ[1]) := by
  ext m x
  induction m using Opposite.rec with | _ m => ?_
  induction m using SimplexCategory.rec with | _ m => ?_
  ext k
  exact congrArg Fin.val (h (x k))

/-- Two adjacent sides of a square of objects whose other two sides are constant have the same
morphism. -/
theorem pathHom_eq_of_square (hX : IsSegalSpace X.zeroSlice)
    [SSet.KanComplex (X.zeroSlice _⦋0⦌)]
    (G : (Δ[1] : SSet.{0}) ⊗ Δ[1] ⟶ X.zeroSlice _⦋0⦌) {r s : Δ[1] ⟶ X.zeroSlice _⦋0⦌}
    {x₀ x₁ : X.Obj}
    (G₀ : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ G = s)
    (G₁ : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ G =
      SSet.const (X.objZero x₁))
    (b₀ : lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ G = r)
    (b₁ : lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ G =
      SSet.const (X.objZero x₁))
    (k₀ : intervalVertex 0 ≫ s = SSet.const (X.objZero x₀))
    (k₁ : intervalVertex 1 ≫ s = SSet.const (X.objZero x₁))
    (hr₀ : intervalVertex 0 ≫ r = SSet.const (X.objZero x₀))
    (hr₁ : intervalVertex 1 ≫ r = SSet.const (X.objZero x₁)) :
    pathHom s k₀ k₁ = pathHom r hr₀ hr₁ := by
  let D : Δ[1] ⟶ X.zeroSlice _⦋0⦌ := lift (𝟙 _) (𝟙 _) ≫ G
  have hD : ∀ i : Fin 2, intervalVertex i ≫ D =
      intervalVertex i ≫ lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ G :=
    fun i => by simp only [D, comp_lift_assoc, Category.comp_id, SSet.comp_const]
  have d₀ : intervalVertex 0 ≫ D = SSet.const (X.objZero x₀) := by rw [hD, b₀, hr₀]
  have d₁ : intervalVertex 1 ≫ D = SSet.const (X.objZero x₁) := by rw [hD, b₁, SSet.comp_const]
  let T (j k : Fin 2) : Δ[2] ⟶ X.zeroSlice _⦋0⦌ :=
    lift (SSet.stdSimplex.map (SimplexCategory.σ j)) (SSet.stdSimplex.map (SimplexCategory.σ k)) ≫ G
  have T₁ := pathHom_comp hX (T 1 0) r (SSet.const (X.objZero x₁)) D
    (by simp only [T, comp_lift_assoc]
        rw [stdSimplex_δ_comp_map_σ_eq_id 2 1 (by decide),
          stdSimplex_δ_comp_map_σ_eq_const 2 0 0 (by decide), b₀])
    (by simp only [T, comp_lift_assoc]
        rw [stdSimplex_δ_comp_map_σ_eq_const 0 1 1 (by decide),
          stdSimplex_δ_comp_map_σ_eq_id 0 0 (by decide), G₁])
    (by simp only [T, comp_lift_assoc]
        rw [stdSimplex_δ_comp_map_σ_eq_id 1 1 (by decide),
          stdSimplex_δ_comp_map_σ_eq_id 1 0 (by decide)])
    hr₀ hr₁ (SSet.comp_const _ _) (SSet.comp_const _ _) d₀ d₁
  have T₂ := pathHom_comp hX (T 0 1) s (SSet.const (X.objZero x₁)) D
    (by simp only [T, comp_lift_assoc]
        rw [stdSimplex_δ_comp_map_σ_eq_const 2 0 0 (by decide),
          stdSimplex_δ_comp_map_σ_eq_id 2 1 (by decide), G₀])
    (by simp only [T, comp_lift_assoc]
        rw [stdSimplex_δ_comp_map_σ_eq_id 0 0 (by decide),
          stdSimplex_δ_comp_map_σ_eq_const 0 1 1 (by decide), b₁])
    (by simp only [T, comp_lift_assoc]
        rw [stdSimplex_δ_comp_map_σ_eq_id 1 0 (by decide),
          stdSimplex_δ_comp_map_σ_eq_id 1 1 (by decide)])
    k₀ k₁ (SSet.comp_const _ _) (SSet.comp_const _ _) d₀ d₁
  rw [pathHom_const, Category.comp_id] at T₁ T₂
  rw [T₂, ← T₁]

/-- An isomorphism between the images of two points under a weak equivalence onto the space of
objects is the morphism of the image of a path between the points. -/
theorem exists_pathHom_lift (hX : IsCompleteSegalSpace X.zeroSlice) {F : SSet.{0}}
    [SSet.KanComplex F] {q : F ⟶ X.zeroSlice _⦋0⦌} (hq : IsWeakEquivalence q) {z₀ z₁ : F _⦋0⦌}
    {x₀ x₁ : X.Obj} (e₀ : q.app (op ⦋0⦌) z₀ = X.objZero x₀)
    (e₁ : q.app (op ⦋0⦌) z₁ = X.objZero x₁) (φ : hoCat.mk x₀ ⟶ hoCat.mk x₁) [IsIso φ] :
    ∃ (h : Δ[1] ⟶ F), intervalVertex 0 ≫ h = SSet.const z₀ ∧
      intervalVertex 1 ≫ h = SSet.const z₁ ∧
      ∃ (h₀ : intervalVertex 0 ≫ h ≫ q = SSet.const (X.objZero x₀))
        (h₁ : intervalVertex 1 ≫ h ≫ q = SSet.const (X.objZero x₁)),
        pathHom (h ≫ q) h₀ h₁ = φ := by
  have := hX.1.1 0
  obtain ⟨r, hr₀, hr₁, hr⟩ := exists_pathHom_eq hX φ
  let g : Δ[0] ⟶ X.zeroSlice _⦋0⦌ := SSet.const (X.objZero x₁)
  -- two points of the contractible homotopy fibre
  let v₀ : Δ[0] ⟶ hoPullback q g := hoPullback.mk (SSet.const z₀) (𝟙 _) (pathSpace.ofHom r)
    (by rw [pathSpace.ofHom_ev, hr₀, SSet.const_comp, e₀])
    (by rw [pathSpace.ofHom_ev, hr₁, Category.id_comp])
  let v₁ : Δ[0] ⟶ hoPullback q g :=
    hoPullback.mk (SSet.const z₁) (𝟙 _) (pathSpace.ofHom (SSet.const (X.objZero x₁)))
      (by rw [pathSpace.ofHom_ev, SSet.comp_const, SSet.const_comp, e₁])
      (by rw [pathSpace.ofHom_ev, SSet.comp_const]; exact Category.id_comp g)
  have := kanComplex_stdSimplex_zero
  have := kanComplex_hoPullback q g
  have : Subsingleton (SSet.π₀ (𝟙_ SSet.{0})) := ⟨fun a b => by
    obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective a
    obtain ⟨b, rfl⟩ := SSet.π₀.mk_surjective b
    exact congrArg SSet.π₀.mk (Subsingleton.elim (α := PUnit) a b)⟩
  have hc : SSet.π₀.mk (SSet.yonedaEquiv v₀) = SSet.π₀.mk (SSet.yonedaEquiv v₁) :=
    (isWeakEquivalence_toUnit_hoFiber_of_isWeakEquivalence hq
      (X.objZero x₁)).bijective_mapπ₀.1 (Subsingleton.elim _ _)
  obtain ⟨E⟩ := nonempty_edge_of_π₀_mk_eq _ hc
  have hE₀ := intervalVertex_zero_comp_edge E
  have hE₁ := intervalVertex_one_comp_edge E
  generalize SSet.yonedaEquiv.symm E.edge = η at hE₀ hE₁
  rw [← eq_const_yonedaEquiv] at hE₀ hE₁
  let h := η ≫ hoPullback.fst q g
  let G := MonoidalClosed.uncurry (η ≫ hoPullback.path q g)
  have G₀ : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ G = h ≫ q := by
    rw [← curry_comp_ev, MonoidalClosed.curry_uncurry, Category.assoc,
      ← hoPullback.condition₀, ← Category.assoc]
  have G₁ : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ G =
      SSet.const (X.objZero x₁) := by
    rw [← curry_comp_ev, MonoidalClosed.curry_uncurry, Category.assoc,
      ← hoPullback.condition₁, ← Category.assoc, SSet.comp_const]
  have G₂ : ∀ (i : Fin 2) (v : Δ[0] ⟶ hoPullback q g) (s : Δ[1] ⟶ X.zeroSlice _⦋0⦌),
      intervalVertex i ≫ η = v → v ≫ hoPullback.path q g = pathSpace.ofHom s →
      lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ G = s := by
    intro i v s hv hs
    refine pathSpace.ofHom_injective ?_
    rw [← intervalVertex_comp_curry_ofHom, MonoidalClosed.curry_uncurry, ← Category.assoc, hv, hs]
  have b₀ : lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ G = r :=
    G₂ 0 v₀ r hE₀ (hoPullback.mk_path _ _ _ _ _)
  have b₁ : lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ G =
      SSet.const (X.objZero x₁) := G₂ 1 v₁ _ hE₁ (hoPullback.mk_path _ _ _ _ _)
  have hh₀ : intervalVertex 0 ≫ h = SSet.const z₀ := by
    rw [← Category.assoc, hE₀]
    exact hoPullback.mk_fst _ _ _ _ _
  have hh₁ : intervalVertex 1 ≫ h = SSet.const z₁ := by
    rw [← Category.assoc, hE₁]
    exact hoPullback.mk_fst _ _ _ _ _
  have k₀ : intervalVertex 0 ≫ h ≫ q = SSet.const (X.objZero x₀) := by
    rw [← Category.assoc, hh₀, SSet.const_comp, e₀]
  have k₁ : intervalVertex 1 ≫ h ≫ q = SSet.const (X.objZero x₁) := by
    rw [← Category.assoc, hh₁, SSet.const_comp, e₁]
  refine ⟨h, hh₀, hh₁, k₀, k₁, ?_⟩
  exact (pathHom_eq_of_square hX.1 G G₀ G₁ b₀ b₁ k₀ k₁ hr₀ hr₁).trans hr

end CobordismLow.DimensionOne
