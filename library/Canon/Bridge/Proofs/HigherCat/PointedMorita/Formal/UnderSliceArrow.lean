import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.UnderSlice
import Canon.Lemmas.HigherCat.PathHom

/-!
# The arrow of a point of the arrows out of a point

A point of the simplicial space of arrows out of `x` is an arrow out of `x`.  Every arrow between
two such points carries, after forgetting `x`, the first arrow to the second one.

## Main definitions and results

* `HigherCat.underSlice.hom`, `HigherCat.underSlice.hom_comp_map_forget`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

section Pair

variable {Z Z' : SSet.{u}}

/-- The pair of two paths along maps from the interval. -/
theorem pathSpace.pair_ofHom (p : Δ[1] ⟶ Z) (q : Δ[1] ⟶ Z') :
    pathSpace.pair (pathSpace.ofHom p) (pathSpace.ofHom q) = pathSpace.ofHom (lift p q) := by
  simp only [pathSpace.pair, pathSpace.ofHom, MonoidalClosed.uncurry_curry, comp_lift]

end Pair

variable {X : SimplicialObject SSet.{u}} {x : (X _⦋0⦌) _⦋0⦌}

namespace underSlice

/-- The target of a point of the arrows out of `x`. -/
noncomputable abbrev target (r : ((underSlice X x) _⦋0⦌) _⦋0⦌) : (X _⦋0⦌) _⦋0⦌ :=
  ((forget X x).app (op ⦋0⦌)).app (op ⦋0⦌) r

/-- The points with a path to a given one, as arrows out of `x`. -/
noncomputable def toMapSpace (r : ((underSlice X x) _⦋0⦌) _⦋0⦌) :
    hoPullback (𝟙 ((underSlice X x) _⦋0⦌)) (SSet.const r : Δ[0] ⟶ _) ⟶
      mapSpace X x (target r) :=
  hoPullback.mk (hoPullback.fst _ _ ≫ hoPullback.fst _ _) (SSet.stdSimplex.isTerminalObj₀.from _)
    (pathSpace.pair (hoPullback.fst _ _ ≫ hoPullback.path _ _)
      (hoPullback.path _ _ ≫ (ihom Δ[1]).map ((forget X x).app (op ⦋0⦌))))
    (by
      refine (comp_lift _ _ _).trans (Eq.trans ?_ (pathSpace.pair_ev _ _ 0).symm)
      refine congrArg₂ lift ?_ ?_
      · exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
          (hoPullback.condition₀ _ _)).trans (Category.assoc _ _ _).symm))
      · refine Eq.trans ?_ ((Category.assoc _ _ _).trans
          (congrArg (_ ≫ ·) (pathSpace.map_ev _ 0))).symm
        refine Eq.trans ?_ ((congrArg (· ≫ _) ((hoPullback.condition₀ _ _).symm.trans
          (Category.comp_id _))).symm.trans (Category.assoc _ _ _))
        refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
        refine congrArg (_ ≫ ·) (congrArg X.map (Quiver.Hom.unop_inj ?_))
        ext i : 3
        fin_cases i
        rfl)
    (by
      refine (comp_lift _ _ _).trans (Eq.trans ?_ (pathSpace.pair_ev _ _ 1).symm)
      refine congrArg₂ lift ?_ ?_
      · refine Eq.trans ?_ ((congrArg (_ ≫ ·) (hoPullback.condition₁ _ _)).trans
          (Category.assoc _ _ _).symm)
        refine Eq.trans ?_ (Category.assoc _ _ _)
        exact congrArg (· ≫ _) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      · refine Eq.trans ?_ ((Category.assoc _ _ _).trans
          (congrArg (_ ≫ ·) (pathSpace.map_ev _ 1))).symm
        refine Eq.trans ?_ ((congrArg (· ≫ _) (hoPullback.condition₁ _ _)).trans
          (Category.assoc _ _ _))
        refine Eq.trans ?_ (Category.assoc _ _ _).symm
        exact (congrArg (· ≫ _) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)).trans
          (congrArg (_ ≫ ·) (SSet.const_comp _ _).symm))

variable (hX : IsSegalSpace X)

include hX in
/-- The points with a path to a given one form one component. -/
theorem subsingleton_π₀_paths (r : ((underSlice X x) _⦋0⦌) _⦋0⦌) :
    Subsingleton (SSet.π₀ (hoPullback (𝟙 ((underSlice X x) _⦋0⦌))
      (SSet.const r : Δ[0] ⟶ _))) := by
  have := (isSegalSpace_underSlice hX x).1 0
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  have := subsingleton_π₀_stdSimplex_zero.{u}
  exact (isWeakEquivalence_hoPullback_snd_of_isIso
    (𝟙 ((underSlice X x) _⦋0⦌)) (SSet.const r : Δ[0] ⟶ _)).bijective_mapπ₀.1.subsingleton

/-- A point with its constant path. -/
noncomputable def constPath (r : ((underSlice X x) _⦋0⦌) _⦋0⦌) :
    Δ[0] ⟶ hoPullback (𝟙 ((underSlice X x) _⦋0⦌)) (SSet.const r : Δ[0] ⟶ _) :=
  hoPullback.lift (a := SSet.const r) (b := 𝟙 _)
    ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- A point of the arrows out of `x` is an arrow out of `x`. -/
noncomputable def hom (r : ((underSlice X x) _⦋0⦌) _⦋0⦌) :
    (⟨x⟩ : HoPoint hX) ⟶ ⟨target r⟩ :=
  SSet.π₀.mk (SSet.yonedaEquiv (constPath r ≫ toMapSpace r))

/-- A point with an edge and its path to `x`, and a path to a given point, give the arrow of the
given point. -/
theorem mk_pathPoint_eq_hom (r : ((underSlice X x) _⦋0⦌) _⦋0⦌)
    (r' : ((underSlice X x) _⦋0⦌) _⦋0⦌) (γ : Δ[1] ⟶ (underSlice X x) _⦋0⦌)
    (h₀ : intervalVertex 0 ≫ γ = SSet.const r') (h₁ : intervalVertex 1 ≫ γ = SSet.const r)
    (a : (X _⦋1⦌) _⦋0⦌) (p : Δ[1] ⟶ X _⦋0⦌)
    (ha : (hoPullback.fst _ _).app (op ⦋0⦌) r' = a)
    (hp : pathSpace.ofHom p = SSet.const r' ≫ hoPullback.path _ _)
    (hp₀ : intervalVertex 0 ≫ p = SSet.const (edgeSource X a))
    (hp₁ : intervalVertex 1 ≫ p = SSet.const x)
    (hq₀ : intervalVertex 0 ≫ γ ≫ (forget X x).app (op ⦋0⦌) = SSet.const (edgeTarget X a))
    (hq₁ : intervalVertex 1 ≫ γ ≫ (forget X x).app (op ⦋0⦌) = SSet.const (target r)) :
    (SSet.π₀.mk (SSet.yonedaEquiv (mapSpace.pathPoint X a p (γ ≫ (forget X x).app (op ⦋0⦌))
      hp₀ hp₁ hq₀ hq₁)) : (⟨x⟩ : HoPoint hX) ⟶ ⟨target r⟩) = hom hX r := by
  let φ : Δ[0] ⟶ hoPullback (𝟙 ((underSlice X x) _⦋0⦌)) (SSet.const r : Δ[0] ⟶ _) :=
    hoPullback.mk (SSet.const r') (𝟙 _) (pathSpace.ofHom γ)
      (by rw [pathSpace.ofHom_ev, h₀, Category.comp_id])
      (by rw [pathSpace.ofHom_ev, h₁, Category.id_comp])
  have e : φ ≫ toMapSpace r =
      mapSpace.pathPoint X a p (γ ≫ (forget X x).app (op ⦋0⦌)) hp₀ hp₁ hq₀ hq₁ := by
    refine (hoPullback.comp_mk _ _ _ _ _ _).trans (hoPullback.mk_congr _ _ ?_ ?_ ?_)
    · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        (hoPullback.mk_fst _ _ _ _ _)).trans ?_)
      exact (SSet.const_comp _ _).trans (congrArg SSet.const ha)
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    · rw [pathSpace.comp_pair, ← pathSpace.pair_ofHom]
      refine congrArg₂ pathSpace.pair ?_ ?_
      · exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
          (hoPullback.mk_fst _ _ _ _ _))).trans hp.symm
      · exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
          (hoPullback.mk_path _ _ _ _ _))).trans (pathSpace.ofHom_map _ _)
  have := subsingleton_π₀_paths hX r
  rw [← e]
  exact (congrArg SSet.π₀.mk (SSet.yonedaEquiv_comp _ _)).trans ((SSet.mapπ₀_mk _ _).symm.trans
    ((congrArg (SSet.mapπ₀ (toMapSpace r)) (Subsingleton.elim _ _)).trans
      ((SSet.mapπ₀_mk _ _).trans (congrArg SSet.π₀.mk (SSet.yonedaEquiv_comp _ _).symm))))

omit hX in
/-- Simplicial maps keep the path to `x`. -/
theorem map_comp_path {c d : SimplexCategoryᵒᵖ} (θ : c ⟶ d) :
    (underSlice X x).map θ ≫ hoPullback.path ((decalage.vertex X).app d)
        ((constSpaceMap (SSet.const x)).app d) =
      hoPullback.path ((decalage.vertex X).app c) ((constSpaceMap (SSet.const x)).app c) :=
  (hoPullback.map_path ((decalage X).map θ) (𝟙 _) (𝟙 (X _⦋0⦌))
    ((decalage.vertex X).naturality θ).symm (by simp)).trans
      ((congrArg (_ ≫ ·) ((ihom (Δ[1] : SSet.{u})).map_id _)).trans (Category.comp_id _))

omit hX in
/-- The ends of an edge keep the path of the edge to `x`. -/
theorem const_comp_path (t : ((underSlice X x) _⦋1⦌) _⦋0⦌) (i : Fin 2) :
    SSet.const (((underSlice X x).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op ⦋0⦌) t) ≫
        hoPullback.path ((decalage.vertex X).app (op ⦋0⦌))
          ((constSpaceMap (SSet.const x)).app (op ⦋0⦌)) =
      (SSet.const t : Δ[0] ⟶ _) ≫ hoPullback.path ((decalage.vertex X).app (op ⦋1⦌))
        ((constSpaceMap (SSet.const x)).app (op ⦋1⦌)) := by
  have e := congrArg (fun k => (SSet.const t : Δ[0] ⟶ _) ≫ k)
    (map_comp_path (X := X) (x := x) (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op)
  rw [← SSet.const_comp]
  exact (Category.assoc _ _ _).trans e

omit hX in
/-- The ends of an edge of the arrows out of `x` have the long edges of the triangle as arrows. -/
theorem fst_map_const (t : ((underSlice X x) _⦋1⦌) _⦋0⦌) (i : Fin 2) (ρ : ⦋1⦌ ⟶ ⦋2⦌)
    (hρ : shiftUp.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) = ρ) :
    (hoPullback.fst _ _).app (op ⦋0⦌) (((underSlice X x).map
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op ⦋0⦌) t) =
        (X.map ρ.op).app (op ⦋0⦌) ((hoPullback.fst _ _).app (op ⦋0⦌) t) := by
  subst hρ
  exact congrArg (fun k => k.app (op ⦋0⦌) t) ((hoPullbackFunctor.fst (decalage.vertex X)
    (constSpaceMap (SSet.const x))).naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op)

omit hX in
/-- The targets of the ends of an edge are the last two vertices of the triangle. -/
theorem target_map_const (t : ((underSlice X x) _⦋1⦌) _⦋0⦌) (i : Fin 2) (j : Fin 3)
    (hij : (j : ℕ) = i + 1) :
    target (((underSlice X x).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op ⦋0⦌) t) =
      triangleVertex X ((hoPullback.fst _ _).app (op ⦋0⦌) t) j := by
  refine (congrArg ((X.map _).app _) (fst_map_const t i _ rfl)).trans ?_
  have e : X.map (shiftUp.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)).op ≫
      X.map (SimplexCategory.δ (n := 0) 0).op =
        X.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ j).op := by
    refine (X.map_comp _ _).symm.trans (congrArg X.map (Quiver.Hom.unop_inj ?_))
    ext k : 3
    fin_cases k
    exact Fin.ext hij.symm
  exact congrArg (fun k => k.app (op ⦋0⦌) ((hoPullback.fst _ _).app (op ⦋0⦌) t)) e

/-- An arrow between two arrows out of `x` carries the first to the second. -/
theorem hom_comp_map_forget (hS : IsSegalSpace (underSlice X x)) {r r' : HoPoint hS}
    (w : r ⟶ r') :
    hom hX r.point ≫ (HoPoint.map (hZ' := hX) (forget X x)).map w = hom hX r'.point := by
  obtain ⟨c, rfl⟩ := SSet.π₀.mk_surjective w
  obtain ⟨t, P, Q, hP₀, hP₁, hQ₀, hQ₁, hc⟩ :=
    mapSpace.exists_eq_pathPoint _ (SSet.yonedaEquiv.symm c)
  obtain rfl : c = SSet.yonedaEquiv (mapSpace.pathPoint _ t P Q hP₀ hP₁ hQ₀ hQ₁) :=
    SSet.yonedaEquiv.symm_apply_eq.1 hc
  let F := forget X x
  let T : (X _⦋2⦌) _⦋0⦌ := (hoPullback.fst _ _).app (op ⦋0⦌) t
  obtain ⟨π, hπ⟩ := pathSpace.exists_ofHom_eq
    (SSet.const t ≫ hoPullback.path ((decalage.vertex X).app (op ⦋1⦌))
      ((constSpaceMap (SSet.const x)).app (op ⦋1⦌)))
  have hπ₀ : intervalVertex 0 ≫ π = SSet.const (triangleVertex X T 0) := by
    rw [← pathSpace.ofHom_ev, hπ]
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hoPullback.condition₀ _ _).symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (SSet.const_comp _ _)).trans
        (SSet.const_comp _ _))))
  have hπ₁ : intervalVertex 1 ≫ π = SSet.const x := by
    rw [← pathSpace.ofHom_ev, hπ]
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hoPullback.condition₁ _ _).symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ (𝟙 _))).trans (Category.id_comp _))))
  have hpath : ∀ i : Fin 2, pathSpace.ofHom π = SSet.const (((underSlice X x).map
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op ⦋0⦌) t) ≫ hoPullback.path _ _ := fun i =>
    hπ.trans (const_comp_path t i).symm
  have hPF₀ : intervalVertex 0 ≫ P ≫ F.app (op ⦋0⦌) = SSet.const (triangleVertex X T 1) := by
    rw [reassoc_of% hP₀, SSet.const_comp]
    exact congrArg SSet.const (target_map_const t 0 1 rfl)
  have hPF₁ : intervalVertex 1 ≫ P ≫ F.app (op ⦋0⦌) = SSet.const (target r.point) := by
    rw [reassoc_of% hP₁, SSet.const_comp]
  have hQF₀ : intervalVertex 0 ≫ Q ≫ F.app (op ⦋0⦌) = SSet.const (triangleVertex X T 2) := by
    rw [reassoc_of% hQ₀, SSet.const_comp]
    exact congrArg SSet.const (target_map_const t 1 2 rfl)
  have hQF₁ : intervalVertex 1 ≫ Q ≫ F.app (op ⦋0⦌) = SSet.const (target r'.point) := by
    rw [reassoc_of% hQ₁, SSet.const_comp]
  refine HoPoint.composite_eq hX ⟨SSet.yonedaEquiv (compSpace.pathPoint X T π
    (P ≫ F.app (op ⦋0⦌)) (Q ≫ F.app (op ⦋0⦌)) hπ₀ hπ₁ hPF₀ hPF₁ hQF₀ hQF₁), ?_, ?_, ?_⟩
  · refine (congrArg SSet.π₀.mk ((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv
      (compSpace.pathPoint_first X _ _ _ _ _ _ _ _ _ _)))).trans ?_
    refine mk_pathPoint_eq_hom hX r.point _ P hP₀ hP₁ _ π (fst_map_const t 0 _ ?_)
      (hpath 0) _ _ _ _
    ext k : 3
    fin_cases k <;> rfl
  · refine (congrArg SSet.π₀.mk ((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv
      (compSpace.pathPoint_second X _ _ _ _ _ _ _ _ _ _)))).trans ?_
    refine Eq.trans ?_ ((SSet.mapπ₀_mk _ _).trans (congrArg SSet.π₀.mk
      ((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv
        (mapSpace.pathPoint_map F t P Q hP₀ hP₁ hQ₀ hQ₁))))).symm
    rfl
  · refine (congrArg SSet.π₀.mk ((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv
      (compSpace.pathPoint_composite X _ _ _ _ _ _ _ _ _ _)))).trans ?_
    refine mk_pathPoint_eq_hom hX r'.point _ Q hQ₀ hQ₁ _ π (fst_map_const t 1 _ ?_)
      (hpath 1) _ _ _ _
    ext k : 3
    fin_cases k <;> rfl

end underSlice

end HigherCat
