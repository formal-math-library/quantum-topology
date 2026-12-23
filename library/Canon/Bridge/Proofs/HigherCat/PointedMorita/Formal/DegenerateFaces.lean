import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.FibreConnected
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.PairArrow
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.PathHomotopy
import Canon.HigherCat.DwyerKan.Witnesses.LevelwiseEquivalence

/-!
# Arrows over degenerate arrows in a homotopy fibre product

An arrow of a levelwise homotopy fibre product of Segal spaces whose two projections lie in the
path components of degenerate arrows is, up to paths, a face of a triangle whose face `d₁` is
degenerate.  The triangle is doubly degenerate in both factors; its path in the base exists as
the triangles of a Segal space over degenerate edges have connected spaces of faces.

## Main results

* `HigherCat.exists_triangle_over_degenerate`
* `HigherCat.IsSegalSpace.subsingleton_π₀_faces`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

/-- A vertex of a simplicial space, seen as a doubly degenerate triangle, has all its faces
degenerate. -/
theorem σ_σ_comp_δ (C : SimplicialObject SSet.{u}) (i : Fin 3) :
    C.σ (0 : Fin 1) ≫ C.σ (0 : Fin 2) ≫ C.δ i = C.σ 0 := by
  simp only [SimplicialObject.σ, SimplicialObject.δ, ← Functor.map_comp, ← op_comp]
  exact congrArg (fun k => C.map k.op) (SimplexCategory.isTerminalZero.hom_ext _ _)

/-- The constant path at a point is the path along the constant map. -/
theorem comp_pathSpace_const {Z : SSet.{u}} (q : Δ[0] ⟶ Z) :
    q ≫ pathSpace.const Z =
      pathSpace.ofHom (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ q) := by
  rw [eq_const_yonedaEquiv q, pathSpace.const_comp_const, SSet.comp_const]

/-- A map from the interval through the point restricts to the map of the point. -/
theorem intervalVertex_comp_from {Z : SSet.{u}} (i : Fin 2) (q : Δ[0] ⟶ Z) :
    intervalVertex i ≫ SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ q = q := by
  rw [← Category.assoc, SSet.stdSimplex.isTerminalObj₀.hom_ext
    (intervalVertex i ≫ SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _), Category.id_comp]

/-- Over a degenerate edge of a Segal space, the triangles with face `d₁` joined to a degenerate
edge have connected spaces of faces `d₂` and of faces `d₀`. -/
theorem IsSegalSpace.subsingleton_π₀_faces {C : SimplicialObject SSet.{u}} (hC : IsSegalSpace C)
    (i : Fin 3) (hi : i ≠ 1) (z : (C _⦋0⦌) _⦋0⦌) :
    Subsingleton (SSet.π₀ (hoPullback (hoPullback.fst (C.δ (1 : Fin 3)) (C.σ (0 : Fin 1)) ≫ C.δ i)
      ((SSet.const z : Δ[0] ⟶ C _⦋0⦌) ≫ C.σ (0 : Fin 1)))) := by
  have := hC.1 0
  have := hC.1 1
  have := hC.1 2
  have h₀ : C.σ (0 : Fin 1) ≫ C.δ (0 : Fin 2) = 𝟙 _ := C.δ_comp_σ_self' (i := 0) (j := 0) rfl
  have h₁ : C.σ (0 : Fin 1) ≫ C.δ (1 : Fin 2) = 𝟙 _ := C.δ_comp_σ_succ' (i := 0) (j := 1) rfl
  have sq := hC.isHomotopyPullback_δ
  rcases (by revert hi; revert i; decide : i = 2 ∨ i = 0) with rfl | rfl
  · exact subsingleton_π₀_faces_over_degenerate (db := C.δ (0 : Fin 3)) (s := C.σ (0 : Fin 2))
      (isWeakEquivalence_hoPullback_fst_comp_face sq h₀) h₁ (C.δ_comp_σ_of_gt (i := 1) (j := 0) (by decide))
      (C.δ_comp_σ_self' (i := 0) (j := 0) rfl) (C.δ_comp_σ_succ' (i := 0) (j := 1) rfl) z
  · exact subsingleton_π₀_faces_over_degenerate (db := C.δ (2 : Fin 3)) (s := C.σ (1 : Fin 2))
      (isWeakEquivalence_hoPullback_fst_comp_face' sq h₁) h₀
      (C.δ_comp_σ_of_le (i := 0) (j := 0) le_rfl)
      (C.δ_comp_σ_succ' (i := 1) (j := 2) rfl) (C.δ_comp_σ_self' (i := 1) (j := 1) rfl) z

variable {A B C : SimplicialObject SSet.{u}} (f : A ⟶ C) (g : B ⟶ C)

/-- An arrow of the homotopy fibre product over degenerate arrows is, up to paths, the face `i`
of a triangle with degenerate face `d₁`. -/
theorem exists_triangle_over_degenerate (hA : ∀ m : ℕ, SSet.KanComplex (A _⦋m⦌))
    (hB : ∀ m : ℕ, SSet.KanComplex (B _⦋m⦌)) (hC : ∀ m : ℕ, SSet.KanComplex (C _⦋m⦌)) (i : Fin 3)
    (hi : ∀ z : (C _⦋0⦌) _⦋0⦌, Subsingleton (SSet.π₀ (hoPullback
      (hoPullback.fst (C.δ (1 : Fin 3)) (C.σ (0 : Fin 1)) ≫ C.δ i)
      ((SSet.const z : Δ[0] ⟶ C _⦋0⦌) ≫ C.σ (0 : Fin 1)))))
    (e : ((hoPullbackFunctor f g) _⦋1⦌) _⦋0⦌) (x : (A _⦋0⦌) _⦋0⦌) (y : (B _⦋0⦌) _⦋0⦌)
    (hx : SSet.π₀.mk (((hoPullbackFunctor.fst f g).app (op ⦋1⦌)).app (op ⦋0⦌) e) =
      SSet.π₀.mk ((A.σ 0).app (op ⦋0⦌) x))
    (hy : SSet.π₀.mk (((hoPullbackFunctor.snd f g).app (op ⦋1⦌)).app (op ⦋0⦌) e) =
      SSet.π₀.mk ((B.σ 0).app (op ⦋0⦌) y)) :
    ∃ (t : ((hoPullbackFunctor f g) _⦋2⦌) _⦋0⦌) (z : ((hoPullbackFunctor f g) _⦋0⦌) _⦋0⦌),
      SSet.π₀.mk ((SimplicialObject.δ (hoPullbackFunctor f g) i).app (op ⦋0⦌) t) = SSet.π₀.mk e ∧
      SSet.π₀.mk ((SimplicialObject.δ (hoPullbackFunctor f g) (1 : Fin 3)).app (op ⦋0⦌) t) =
        SSet.π₀.mk ((SimplicialObject.σ (hoPullbackFunctor f g) (0 : Fin 1)).app (op ⦋0⦌) z) := by
  have := hA 1
  have := hB 1
  have := hC 0
  have := hC 1
  have := hC 2
  obtain ⟨e, rfl⟩ := SSet.yonedaEquiv.surjective e
  -- move the arrow over the two degenerate arrows
  obtain ⟨e', he₁, he₂, he⟩ := exists_point_of_π₀_eq (f := f.app (op ⦋1⦌)) (g := g.app (op ⦋1⦌))
    e ((A.σ 0).app (op ⦋0⦌) x) ((B.σ 0).app (op ⦋0⦌) y)
    ((congrArg SSet.π₀.mk (SSet.yonedaEquiv_comp _ _)).trans hx)
    ((congrArg SSet.π₀.mk (SSet.yonedaEquiv_comp _ _)).trans hy)
  obtain ⟨γ, hγ⟩ := pathSpace.exists_ofHom_eq (e' ≫ hoPullback.path _ _)
  replace he₁ : e' ≫ hoPullback.fst _ _ = SSet.const x ≫ A.σ 0 :=
    he₁.trans (SSet.const_comp _ _).symm
  replace he₂ : e' ≫ hoPullback.snd _ _ = SSet.const y ≫ B.σ 0 :=
    he₂.trans (SSet.const_comp _ _).symm
  have mA : A.σ (0 : Fin 1) ≫ f.app (op ⦋1⦌) = f.app (op ⦋0⦌) ≫ C.σ (0 : Fin 1) := f.naturality _
  have mB : B.σ (0 : Fin 1) ≫ g.app (op ⦋1⦌) = g.app (op ⦋0⦌) ≫ C.σ (0 : Fin 1) := g.naturality _
  have nA : A.σ (0 : Fin 1) ≫ A.σ (0 : Fin 2) ≫ f.app (op ⦋2⦌) =
      f.app (op ⦋0⦌) ≫ C.σ (0 : Fin 1) ≫ C.σ (0 : Fin 2) := by
    simp [SimplicialObject.σ]
  have nB : B.σ (0 : Fin 1) ≫ B.σ (0 : Fin 2) ≫ g.app (op ⦋2⦌) =
      g.app (op ⦋0⦌) ≫ C.σ (0 : Fin 1) ≫ C.σ (0 : Fin 2) := by
    simp [SimplicialObject.σ]
  -- the two ends, as doubly degenerate triangles
  let c₀ : Δ[0] ⟶ C _⦋0⦌ := SSet.const x ≫ f.app (op ⦋0⦌)
  let c₁ : Δ[0] ⟶ C _⦋0⦌ := SSet.const y ≫ g.app (op ⦋0⦌)
  let r : C _⦋0⦌ ⟶ hoPullback (C.δ (1 : Fin 3)) (C.σ (0 : Fin 1)) :=
    hoPullback.lift (a := C.σ (0 : Fin 1) ≫ C.σ (0 : Fin 2)) (b := 𝟙 _)
      (by rw [Category.assoc, σ_σ_comp_δ, Category.id_comp])
  let D := hoPullback.fst (C.δ (1 : Fin 3)) (C.σ (0 : Fin 1)) ≫ C.δ i
  have hrD : r ≫ D = C.σ (0 : Fin 1) := by simp [r, D, σ_σ_comp_δ]
  have hc₁ : c₁ = SSet.const (SSet.yonedaEquiv c₁) := eq_const_yonedaEquiv c₁
  have hγ₀ : intervalVertex 0 ≫ γ = c₀ ≫ C.σ (0 : Fin 1) := by
    rw [← pathSpace.ofHom_ev, hγ, Category.assoc, ← hoPullback.condition₀, reassoc_of% he₁,
      mA, ← Category.assoc]
  have hγ₁ : intervalVertex 1 ≫ γ = c₁ ≫ C.σ (0 : Fin 1) := by
    rw [← pathSpace.ofHom_ev, hγ, Category.assoc, ← hoPullback.condition₁, reassoc_of% he₂,
      mB, ← Category.assoc]
  let T₀ : Δ[0] ⟶ hoPullback D (c₁ ≫ C.σ (0 : Fin 1)) :=
    hoPullback.mk (c₀ ≫ r) (𝟙 _) (pathSpace.ofHom γ)
      (by rw [pathSpace.ofHom_ev, hγ₀, Category.assoc, hrD])
      (by rw [pathSpace.ofHom_ev, hγ₁, Category.id_comp])
  let T₁ : Δ[0] ⟶ hoPullback D (c₁ ≫ C.σ (0 : Fin 1)) :=
    hoPullback.lift (a := c₁ ≫ r) (b := 𝟙 _) (by rw [Category.assoc, hrD, Category.id_comp])
  have hsub : Subsingleton (SSet.π₀ (hoPullback D (c₁ ≫ C.σ (0 : Fin 1)))) := by
    rw [hc₁]
    exact hi _
  have := kanComplex_hoPullback (C.δ (1 : Fin 3)) (C.σ (0 : Fin 1))
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  have := kanComplex_hoPullback D (c₁ ≫ C.σ (0 : Fin 1))
  obtain ⟨ed⟩ := nonempty_edge_of_π₀_mk_eq _
    (Subsingleton.elim (SSet.π₀.mk (SSet.yonedaEquiv T₀)) (SSet.π₀.mk (SSet.yonedaEquiv T₁)))
  have E₀ : intervalVertex 0 ≫ SSet.yonedaEquiv.symm ed.edge = T₀ :=
    (intervalVertex_zero_comp_edge ed).trans (eq_const_yonedaEquiv T₀).symm
  have E₁ : intervalVertex 1 ≫ SSet.yonedaEquiv.symm ed.edge = T₁ :=
    (intervalVertex_one_comp_edge ed).trans (eq_const_yonedaEquiv T₁).symm
  generalize SSet.yonedaEquiv.symm ed.edge = E at E₀ E₁
  -- the path of triangles, and its square over the path of the arrow
  let δ' := E ≫ hoPullback.fst D _
  have hδ₀ : intervalVertex 0 ≫ δ' = c₀ ≫ r := by
    simp only [δ', reassoc_of% E₀, T₀, hoPullback.mk_fst]
  have hδ₁ : intervalVertex 1 ≫ δ' = c₁ ≫ r := by
    simp only [δ', reassoc_of% E₁, T₁, hoPullback.lift_fst]
  let T : Δ[0] ⟶ (hoPullbackFunctor f g) _⦋2⦌ :=
    hoPullback.mk (SSet.const x ≫ A.σ (0 : Fin 1) ≫ A.σ (0 : Fin 2))
      (SSet.const y ≫ B.σ (0 : Fin 1) ≫ B.σ (0 : Fin 2))
      (pathSpace.ofHom (δ' ≫ hoPullback.fst _ _))
      (by simp only [pathSpace.ofHom_ev, reassoc_of% hδ₀, r, Category.assoc, nA,
        hoPullback.lift_fst]; exact (Category.assoc _ _ _).symm)
      (by simp only [pathSpace.ofHom_ev, reassoc_of% hδ₁, r, Category.assoc, nB,
        hoPullback.lift_fst]; exact (Category.assoc _ _ _).symm)
  let Zp : Δ[0] ⟶ (hoPullbackFunctor f g) _⦋0⦌ :=
    hoPullback.mk (SSet.const x) (SSet.const y) (pathSpace.ofHom (δ' ≫ hoPullback.snd _ _))
      (by rw [pathSpace.ofHom_ev, reassoc_of% hδ₀]; simp [c₀, r])
      (by rw [pathSpace.ofHom_ev, reassoc_of% hδ₁]; simp [c₁, r])
  refine ⟨SSet.yonedaEquiv T, SSet.yonedaEquiv Zp, ?_, ?_⟩
  · refine ((congrArg SSet.π₀.mk (SSet.yonedaEquiv_comp _ _).symm).trans ?_).trans he
    have hM : MonoidalClosed.curry (MonoidalClosed.uncurry (E ≫ hoPullback.path _ _)) =
      E ≫ hoPullback.path _ _ := MonoidalClosed.curry_uncurry _
    generalize MonoidalClosed.uncurry (E ≫ hoPullback.path _ _) = M at hM
    have hsnd : (e' ≫ hoPullback.snd _ _) ≫ g.app (op ⦋1⦌) = c₁ ≫ C.σ 0 := by
      rw [he₂, Category.assoc, mB, ← Category.assoc]
    have hend : E ≫ hoPullback.snd D _ = SSet.stdSimplex.isTerminalObj₀.from _ :=
      SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    refine (π₀_mk_eq_of_square M e' _ ?_ ?_ ?_ ?_ ?_ ?_).symm
    · refine ((hoPullback.mk_map_fst (f.naturality _).symm (g.naturality _).symm).trans ?_).trans
        he₁.symm
      exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
        ((Category.assoc _ _ _).trans (σ_σ_comp_δ A i)))
    · refine ((hoPullback.mk_map_snd (f.naturality _).symm (g.naturality _).symm).trans ?_).trans
        he₂.symm
      exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
        ((Category.assoc _ _ _).trans (σ_σ_comp_δ B i)))
    · rw [← intervalVertex_comp_curry_ofHom, hM, reassoc_of% E₀, hoPullback.mk_path, hγ]
    · refine (hoPullback.mk_map_path (f.naturality _).symm (g.naturality _).symm).trans ?_
      rw [← curry_comp_ev, hM, pathSpace.ofHom_map]
      simp only [δ', D, Category.assoc, ← hoPullback.condition₀]
      rfl
    · rw [← curry_comp_ev, hM, hsnd, Category.assoc, ← hoPullback.condition₁, reassoc_of% hend]
    · apply pathSpace.ofHom_injective
      rw [← intervalVertex_comp_curry_ofHom, hM, reassoc_of% E₁, hoPullback.lift_path, hsnd,
        Category.assoc, reassoc_of% hrD, eq_const_yonedaEquiv (c₁ ≫ C.σ (0 : Fin 1)),
        ← Category.assoc c₁, eq_const_yonedaEquiv (c₁ ≫ C.σ (0 : Fin 1)),
        pathSpace.const_comp_const, SSet.comp_const, SSet.yonedaEquiv_const]
  · refine ((congrArg SSet.π₀.mk (SSet.yonedaEquiv_comp _ _).symm).trans ?_).trans
      (congrArg SSet.π₀.mk (SSet.yonedaEquiv_comp _ _))
    obtain ⟨s, hs, hs', es⟩ := hoPullback.exists_path_of_paths
      (f := f.app (op ⦋1⦌)) (g := g.app (op ⦋1⦌))
      (SSet.stdSimplex.isTerminalObj₀.from _ ≫ SSet.const x ≫ A.σ (0 : Fin 1))
      (SSet.stdSimplex.isTerminalObj₀.from _ ≫ SSet.const y ≫ B.σ (0 : Fin 1))
      (δ' ≫ hoPullback.path _ _)
      (by
        simp only [reassoc_of% hδ₀, r, hoPullback.lift_path, Category.assoc,
          reassoc_of% (σ_σ_comp_δ C 1), mA]
        rw [← Category.assoc (SSet.const x), ← Category.assoc (SSet.const x ≫ _),
          comp_pathSpace_const])
      (by
        simp only [reassoc_of% hδ₁, r, hoPullback.lift_path, Category.assoc,
          reassoc_of% (σ_σ_comp_δ C 1), mB]
        rw [← Category.assoc (SSet.const y), ← Category.assoc (SSet.const y ≫ _),
          comp_pathSpace_const])
    have es₀ : intervalVertex 0 ≫ s = T ≫ SimplicialObject.δ (hoPullbackFunctor f g) (1 : Fin 3) := by
      refine hoPullback.hom_ext_of_components hs hs' (es 0) ?_ ?_ ?_
      · refine Eq.trans ?_ (hoPullback.mk_map_fst (f.naturality _).symm (g.naturality _).symm).symm
        rw [intervalVertex_comp_from, Category.assoc, Category.assoc]
        exact congrArg (_ ≫ ·) (σ_σ_comp_δ A 1).symm
      · refine Eq.trans ?_ (hoPullback.mk_map_snd (f.naturality _).symm (g.naturality _).symm).symm
        rw [intervalVertex_comp_from, Category.assoc, Category.assoc]
        exact congrArg (_ ≫ ·) (σ_σ_comp_δ B 1).symm
      · refine Eq.trans ?_ (hoPullback.mk_map_path (f.naturality _).symm (g.naturality _).symm).symm
        rw [pathSpace.ofHom_map, Category.assoc, ← hoPullback.condition₀, Category.assoc]
        rfl
    have es₁ : intervalVertex 1 ≫ s = Zp ≫ SimplicialObject.σ (hoPullbackFunctor f g) (0 : Fin 1) := by
      refine hoPullback.hom_ext_of_components hs hs' (es 1) ?_ ?_ ?_
      · refine Eq.trans ?_ (hoPullback.mk_map_fst (f.naturality _).symm (g.naturality _).symm).symm
        rw [intervalVertex_comp_from]
        rfl
      · refine Eq.trans ?_ (hoPullback.mk_map_snd (f.naturality _).symm (g.naturality _).symm).symm
        rw [intervalVertex_comp_from]
        rfl
      · refine Eq.trans ?_ (hoPullback.mk_map_path (f.naturality _).symm (g.naturality _).symm).symm
        rw [pathSpace.ofHom_map, Category.assoc, ← hoPullback.condition₁, Category.assoc]
        rfl
    rw [← es₀, ← es₁]
    exact π₀_mk_intervalVertex_comp s 0 1

end HigherCat
