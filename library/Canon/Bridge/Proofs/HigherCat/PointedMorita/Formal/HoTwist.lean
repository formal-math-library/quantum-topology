import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.UnderSliceInitial
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.PairArrow

/-!
# Two arrows over a cover differ by a twist

Along a square of Segal spaces that is a homotopy pullback at every level, two arrows of the
corner with equal images in both sides and a path as common image differ by an invertible
endomorphism of the target: in the arrows out of the source, the images are joined by arrows
which agree over the common face, because nothing but the identity starts at an identity there.

## Main results

* `HigherCat.HoPoint.exists_comp_eq_of_cover`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

variable {X X' : SimplicialObject SSet.{u}}

namespace underSlice

/-- An arrow out of `x`, as a point of the arrows out of `x`. -/
noncomputable def ofArrow (x y : (X _⦋0⦌) _⦋0⦌) :
    mapSpace X x y ⟶ (underSlice X x) _⦋0⦌ :=
  hoPullback.mk (hoPullback.fst _ _) (SSet.stdSimplex.isTerminalObj₀.from _)
    (hoPullback.path _ _ ≫ (ihom Δ[1]).map (fst _ _))
    (by
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (pathSpace.map_ev _ 0))).symm
      refine Eq.trans ?_ (Category.assoc _ _ _)
      refine Eq.trans ?_ (congrArg (· ≫ _) (hoPullback.condition₀ _ _))
      exact (congrArg (_ ≫ ·) (lift_fst _ _).symm).trans (Category.assoc _ _ _).symm)
    (by
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (pathSpace.map_ev _ 1))).symm
      refine Eq.trans ?_ (Category.assoc _ _ _)
      refine Eq.trans ?_ (congrArg (· ≫ _) (hoPullback.condition₁ _ _))
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      exact (congrArg (· ≫ _) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)).trans
        (congrArg (_ ≫ ·) (lift_fst _ _).symm))

/-- The point of the image of an arrow is the image of the point. -/
theorem ofArrow_map (φ : X ⟶ X') (x y : (X _⦋0⦌) _⦋0⦌) :
    ofArrow x y ≫ (underSlice.map φ rfl).app (op ⦋0⦌) =
      mapSpace.map φ x y ≫
        ofArrow ((φ.app (op ⦋0⦌)).app (op ⦋0⦌) x) ((φ.app (op ⦋0⦌)).app (op ⦋0⦌) y) := by
  refine hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hoPullback.map_fst _ _ _
      (decalage.vertex_app_naturality φ _) (const_comp_app_zero φ rfl))).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (hoPullback.mk_fst _ _ _ _ _)).trans ?_)
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (hoPullback.mk_fst _ _ _ _ _))).symm
    exact (hoPullback.map_fst _ _ _ _ _).symm
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hoPullback.map_path _ _ _
      (decalage.vertex_app_naturality φ _) (const_comp_app_zero φ rfl))).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (hoPullback.mk_path _ _ _ _ _)).trans ?_)
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (hoPullback.mk_path _ _ _ _ _))).symm
    exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Functor.map_comp _ _ _).symm.trans
      ((congrArg _ (tensorHom_fst _ _).symm).trans (Functor.map_comp _ _ _))))).trans
        (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
          (hoPullback.map_path _ _ _ _ _).symm)).trans (Category.assoc _ _ _))

/-- A point with a degenerate arrow lies in the component of the identity. -/
theorem π₀_mk_eq_idPoint {x : (X _⦋0⦌) _⦋0⦌} (r : ((underSlice X x) _⦋0⦌) _⦋0⦌)
    (c : (X _⦋0⦌) _⦋0⦌)
    (hr : (SSet.const r : Δ[0] ⟶ _) ≫ simplex X x 0 = SSet.const c ≫ X.σ 0) :
    SSet.π₀.mk r = SSet.π₀.mk (idPoint X x) := by
  obtain ⟨γ, hγ⟩ := pathSpace.exists_ofHom_eq (SSet.const r ≫ contract X x)
  have h₀ : intervalVertex 0 ≫ γ = SSet.const r := by
    rw [← pathSpace.ofHom_ev, hγ, Category.assoc, contract_ev_zero]
    refine hom_ext ?_ ?_
    · have e : extraDegeneracy (X := X) (x := x) 0 ≫ simplex X x 1 = simplex X x 0 ≫ X.σ 0 :=
        extraDegeneracy_simplex 0
      rw [Category.assoc, Category.assoc, map_const_zero_simplex, reassoc_of% e,
        reassoc_of% hr, hr]
      refine congrArg (SSet.const c ≫ ·) ?_
      refine (congrArg (X.σ 0 ≫ ·) (X.map_comp _ _).symm).trans ((X.map_comp _ _).symm.trans
        (congrArg X.map (Quiver.Hom.unop_inj ?_)))
      exact Subsingleton.elim _ _
    · rw [Category.assoc, Category.assoc, map_pathTo, extraDegeneracy_pathTo]
  have h₁ : intervalVertex 1 ≫ γ = SSet.const (idPoint X x) := vertex_one_eq hγ
  have h := π₀_mk_intervalVertex_comp γ 0 1
  rwa [h₀, h₁, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h

variable (hX : IsSegalSpace X) {x y : (X _⦋0⦌) _⦋0⦌}

include hX in
/-- Every arrow out of `x` is the arrow of its point up to an isomorphism. -/
theorem exists_hom_comp_eq (c : (mapSpace X x y) _⦋0⦌) :
    ∃ j : (⟨target ((ofArrow x y).app (op ⦋0⦌) c)⟩ : HoPoint hX) ⟶ ⟨y⟩,
      IsIso j ∧ hom hX ((ofArrow x y).app (op ⦋0⦌) c) ≫ j = SSet.π₀.mk c := by
  obtain ⟨a, P, Q, hP₀, hP₁, hQ₀, hQ₁, hc⟩ :=
    mapSpace.exists_eq_pathPoint _ (SSet.yonedaEquiv.symm c)
  obtain rfl : c = SSet.yonedaEquiv (mapSpace.pathPoint _ a P Q hP₀ hP₁ hQ₀ hQ₁) :=
    SSet.yonedaEquiv.symm_apply_eq.1 hc
  let r := (ofArrow x y).app (op ⦋0⦌)
    (SSet.yonedaEquiv (mapSpace.pathPoint _ a P Q hP₀ hP₁ hQ₀ hQ₁))
  have hr : SSet.const r = mapSpace.pathPoint X a P Q hP₀ hP₁ hQ₀ hQ₁ ≫ ofArrow x y :=
    (congrArg SSet.const (SSet.yonedaEquiv_comp _ _).symm).trans (eq_const_yonedaEquiv _).symm
  have hfst : (hoPullback.fst _ _).app (op ⦋0⦌) r = a :=
    eq_of_const_eq ((SSet.const_comp _ _).symm.trans ((congrArg (· ≫ _) hr).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hoPullback.mk_fst _ _ _ _ _)).trans
        (hoPullback.mk_fst _ _ _ _ _)))))
  have hpath : pathSpace.ofHom P = SSet.const r ≫ hoPullback.path _ _ := by
    refine Eq.trans ?_ ((congrArg (· ≫ _) hr).trans (Category.assoc _ _ _)).symm
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (hoPullback.mk_path _ _ _ _ _)).symm
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine Eq.trans ?_ (congrArg (· ≫ _) (hoPullback.mk_path _ _ _ _ _)).symm
    rw [pathSpace.ofHom_map]
    exact congrArg pathSpace.ofHom (lift_fst P Q).symm
  have htgt : target r = edgeTarget X a := by
    refine (congrArg ((X.map (SimplexCategory.δ (n := 0) 0).op).app (op ⦋0⦌)) hfst).trans ?_
    exact congrArg (fun k => (X.map k).app (op ⦋0⦌) a)
      (Quiver.Hom.unop_inj (by ext k : 3; fin_cases k; rfl))
  let s := edgeTarget X a
  have hs : intervalVertex 1 ≫ SSet.const s = (SSet.const (target r) : Δ[0] ⟶ _) := by
    rw [SSet.comp_const, htgt]
  have hj₀ : intervalVertex 0 ≫ SSet.const s =
      (SSet.const (edgeSource X ((X.σ 0).app (op ⦋0⦌) s)) : Δ[0] ⟶ _) := by
    rw [SSet.comp_const]
    exact congrArg SSet.const
      (congrArg (fun k => k.app (op ⦋0⦌) s) (σ_comp_map_const X 0)).symm
  have hj₂ : intervalVertex 0 ≫ Q =
      SSet.const (edgeTarget X ((X.σ 0).app (op ⦋0⦌) s)) :=
    hQ₀.trans (congrArg SSet.const
      (congrArg (fun k => k.app (op ⦋0⦌) s) (σ_comp_map_const X 1)).symm)
  obtain ⟨⟨g, hg⟩, ⟨g', hg'⟩⟩ := (isInvertible_iff_pathPoint X hX.1 ((X.σ 0).app (op ⦋0⦌) s)
    (SSet.const s) Q hj₀ hs hj₂ hQ₁).1 (isInvertible_σ_zero X s)
  let j : (⟨target r⟩ : HoPoint hX) ⟶ ⟨y⟩ := SSet.π₀.mk (SSet.yonedaEquiv
    (mapSpace.pathPoint X ((X.σ 0).app (op ⦋0⦌) s) (SSet.const s) Q hj₀ hs hj₂ hQ₁))
  refine ⟨j, (HoPoint.isIso_iff j).2 ⟨⟨⟨y, target r, g⟩, _, _, _, _, _, _, hg, rfl, rfl, rfl⟩,
    ⟨⟨y, target r, g'⟩, _, _, _, _, _, _, hg', rfl, rfl, rfl⟩⟩, ?_⟩
  let T : (X _⦋2⦌) _⦋0⦌ := (X.σ (1 : Fin 2)).app (op ⦋0⦌) a
  have f₂ : (X.δ 2).app (op ⦋0⦌) T = a :=
    congrArg (fun k => k.app (op ⦋0⦌) a) (X.δ_comp_σ_succ' (i := (1 : Fin 2)) (j := 2) rfl)
  have f₁ : (X.δ 1).app (op ⦋0⦌) T = a :=
    congrArg (fun k => k.app (op ⦋0⦌) a) (X.δ_comp_σ_self' (i := (1 : Fin 2)) (j := 1) rfl)
  have f₀ : (X.δ 0).app (op ⦋0⦌) T = (X.σ 0).app (op ⦋0⦌) s := by
    refine (congrArg (fun k => k.app (op ⦋0⦌) a) (X.δ_comp_σ_of_le (i := (0 : Fin 2))
      (j := (0 : Fin 1)) le_rfl)).trans ?_
    exact congrArg (fun k => (X.σ 0).app (op ⦋0⦌) ((X.map k).app (op ⦋0⦌) a))
      (Quiver.Hom.unop_inj (by ext k : 3; fin_cases k; rfl))
  have v₀ : intervalVertex 0 ≫ P = SSet.const (triangleVertex X T 0) :=
    hP₀.trans (congrArg SSet.const ((congrArg (edgeSource X) f₂.symm).trans (edgeSource_δ X T 2)))
  have v₁ : intervalVertex 0 ≫ SSet.const s = SSet.const (triangleVertex X T 1) :=
    hj₀.trans (congrArg SSet.const ((congrArg (edgeSource X) f₀.symm).trans (edgeSource_δ X T 0)))
  have v₂ : intervalVertex 0 ≫ Q = SSet.const (triangleVertex X T 2) :=
    hj₂.trans (congrArg SSet.const ((congrArg (edgeTarget X) f₀.symm).trans (edgeTarget_δ X T 0)))
  refine HoPoint.composite_eq hX ⟨SSet.yonedaEquiv (compSpace.pathPoint X T P (SSet.const s) Q v₀
    hP₁ v₁ hs v₂ hQ₁), ?_, ?_, ?_⟩
  · refine (congrArg SSet.π₀.mk ((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg
      SSet.yonedaEquiv (compSpace.pathPoint_first X _ _ _ _ _ _ _ _ _ _)))).trans ?_
    have hγ : (SSet.const r : Δ[1] ⟶ _) ≫ (forget X x).app (op ⦋0⦌) = SSet.const s := by
      rw [SSet.const_comp]
      exact congrArg SSet.const htgt
    refine Eq.trans ?_ (mk_pathPoint_eq_hom hX r r (SSet.const r) (SSet.comp_const _ _)
      (SSet.comp_const _ _) a P hfst hpath hP₀ hP₁ (by rw [hγ, SSet.comp_const])
      (by rw [hγ, hs]))
    exact congrArg (fun k => SSet.π₀.mk (SSet.yonedaEquiv k))
      ((mapSpace.pathPoint_congr X f₂ P (SSet.const s) _ _ _ _ hP₀ (SSet.comp_const _ s)).trans
        (hoPullback.mk_congr _ _ rfl rfl (by rw [hγ])))
  · exact congrArg SSet.π₀.mk ((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv
      ((compSpace.pathPoint_second X _ _ _ _ _ _ _ _ _ _).trans
        (mapSpace.pathPoint_congr X f₀ _ Q _ _ _ _ _ _))))
  · exact congrArg SSet.π₀.mk ((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv
      ((compSpace.pathPoint_composite X _ _ _ _ _ _ _ _ _ _).trans
        (mapSpace.pathPoint_congr X f₁ P Q _ _ _ _ _ _))))

/-- The class of the point of an arrow, as a function of the class of the arrow. -/
noncomputable abbrev classOfArrow {x y : (X _⦋0⦌) _⦋0⦌} :
    SSet.π₀ (mapSpace X x y) → SSet.π₀ ((underSlice X x) _⦋0⦌) :=
  SSet.mapπ₀ (ofArrow x y)

include hX in
/-- The point of a path arrow lies in the component of the identity. -/
theorem classOfArrow_eq_idPoint {x y : (X _⦋0⦌) _⦋0⦌} (v : (⟨x⟩ : HoPoint hX) ⟶ ⟨y⟩)
    (hv : HoPoint.IsPath v) : classOfArrow v = SSet.π₀.mk (idPoint X x) := by
  obtain ⟨⟨z, w, c⟩, hs, ht, e⟩ := hv
  obtain rfl : z = x := hs
  obtain rfl : w = y := ht
  obtain ⟨c, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨a, P, Q, hP₀, hP₁, hQ₀, hQ₁, hc⟩ :=
    mapSpace.exists_eq_pathPoint _ (SSet.yonedaEquiv.symm c)
  obtain rfl : c = SSet.yonedaEquiv (mapSpace.pathPoint _ a P Q hP₀ hP₁ hQ₀ hQ₁) :=
    SSet.yonedaEquiv.symm_apply_eq.1 hc
  have hw : ((constMap X).app (op ⦋0⦌)).app (op ⦋0⦌) w = w := constMap_app_zero_apply X w
  have hz : ((constMap X).app (op ⦋0⦌)).app (op ⦋0⦌) z = z := constMap_app_zero_apply X z
  rw [HoArrow.map_mk_pathPoint (constMap X) hz hw] at e
  obtain rfl := eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj e).2)).2
  refine (SSet.mapπ₀_mk _ _).trans (π₀_mk_eq_idPoint _ a ?_)
  rw [← SSet.yonedaEquiv_comp, ← eq_const_yonedaEquiv, Category.assoc]
  refine ((congrArg (_ ≫ ·) (hoPullback.mk_fst _ _ _ _ _)).trans
    (hoPullback.mk_fst _ _ _ _ _)).trans ((SSet.const_comp _ _).symm.trans ?_)
  exact congrArg (SSet.const a ≫ X.map ·) (Quiver.Hom.unop_inj (Subsingleton.elim _ _))

end underSlice

namespace HoPoint

variable {W A B C : SimplicialObject SSet.{u}} {da : W ⟶ A} {db : W ⟶ B} {f : A ⟶ C} {g : B ⟶ C}
  (sW : IsSegalSpace W) (sA : IsSegalSpace A) (sB : IsSegalSpace B) (sC : IsSegalSpace C)
  (h : ∀ b, IsHomotopyPullback (da.app b) (db.app b) (f.app b) (g.app b))

open underSlice in
include h in
/-- Two arrows of the corner with equal images in both sides and a path as common image differ by
an invertible endomorphism of the target. -/
theorem exists_comp_eq_of_cover {p q : HoPoint sW} (v v' : p ⟶ q)
    (hA : (map (hZ' := sA) da).map v = (map (hZ' := sA) da).map v')
    (hB : (map (hZ' := sB) db).map v = (map (hZ' := sB) db).map v')
    (hC : IsPath ((map (hZ' := sC) f).map ((map (hZ' := sA) da).map v))) :
    ∃ t : q ⟶ q, IsIso t ∧ v ≫ t = v' := by
  obtain ⟨x⟩ := p
  obtain ⟨y⟩ := q
  obtain ⟨c, rfl⟩ := SSet.π₀.mk_surjective v
  obtain ⟨c', rfl⟩ := SSet.π₀.mk_surjective v'
  obtain ⟨j, hj, ej⟩ := exists_hom_comp_eq sW c
  obtain ⟨j', hj', ej'⟩ := exists_hom_comp_eq sW c'
  let r : HoPoint (isSegalSpace_underSlice sW x) := ⟨(ofArrow x y).app (op ⦋0⦌) c⟩
  let r' : HoPoint (isSegalSpace_underSlice sW x) := ⟨(ofArrow x y).app (op ⦋0⦌) c'⟩
  let xA := (da.app (op ⦋0⦌)).app (op ⦋0⦌) x
  let xB := (db.app (op ⦋0⦌)).app (op ⦋0⦌) x
  let z := (f.app (op ⦋0⦌)).app (op ⦋0⦌) xA
  have hz : (g.app (op ⦋0⦌)).app (op ⦋0⦌) xB = z :=
    (congrArg (fun k => k.app (op ⦋0⦌) x) (h (op ⦋0⦌)).w).symm
  let Fa := map (hZ := isSegalSpace_underSlice sW x) (hZ' := isSegalSpace_underSlice sA xA)
    (underSlice.map da rfl)
  let Fb := map (hZ := isSegalSpace_underSlice sW x) (hZ' := isSegalSpace_underSlice sB xB)
    (underSlice.map db rfl)
  let Gf := map (hZ := isSegalSpace_underSlice sA xA) (hZ' := isSegalSpace_underSlice sC z)
    (underSlice.map f rfl)
  let Gg := map (hZ := isSegalSpace_underSlice sB xB) (hZ' := isSegalSpace_underSlice sC z)
    (underSlice.map g hz)
  have nat : ∀ {X X' : SimplicialObject SSet.{u}} (φ : X ⟶ X') {x y : (X _⦋0⦌) _⦋0⦌}
      (c : (mapSpace X x y) _⦋0⦌),
      SSet.π₀.mk (((underSlice.map φ rfl).app (op ⦋0⦌)).app (op ⦋0⦌)
        ((ofArrow x y).app (op ⦋0⦌) c)) =
        classOfArrow (SSet.mapπ₀ (mapSpace.map φ x y) (SSet.π₀.mk c)) := fun φ x y c => by
    rw [classOfArrow, SSet.mapπ₀_mk, SSet.mapπ₀_mk]
    exact congrArg (fun k => SSet.π₀.mk (k.app (op ⦋0⦌) c)) (ofArrow_map φ x y)
  -- the two points have images in the same components
  have eA : SSet.π₀.mk (Fa.obj r).point = SSet.π₀.mk (Fa.obj r').point :=
    (nat da c).trans ((congrArg classOfArrow hA).trans (nat da c').symm)
  have eB : SSet.π₀.mk (Fb.obj r).point = SSet.π₀.mk (Fb.obj r').point :=
    (nat db c).trans ((congrArg classOfArrow hB).trans (nat db c').symm)
  obtain ⟨wA⟩ := nonempty_iso_of_π₀_eq eA
  obtain ⟨wB⟩ := nonempty_iso_of_π₀_eq eB
  have eC : SSet.π₀.mk (Gf.obj (Fa.obj r)).point = SSet.π₀.mk (underSlice.idPoint C z) := by
    refine ((congrArg SSet.π₀.mk ?_).trans (nat f ((mapSpace.map da x y).app (op ⦋0⦌) c))).trans
      (classOfArrow_eq_idPoint sC _ hC)
    exact congrArg (((underSlice.map f rfl).app (op ⦋0⦌)).app (op ⦋0⦌))
      (congrArg (fun k => k.app (op ⦋0⦌) c) (ofArrow_map da x y))
  have eC' : SSet.π₀.mk (Gf.obj (Fa.obj r')).point = SSet.π₀.mk (underSlice.idPoint C z) :=
    ((SSet.mapπ₀_mk _ _).symm.trans ((congrArg (SSet.mapπ₀ _) eA.symm).trans
      (SSet.mapπ₀_mk _ _))).trans eC
  have sq : ∀ r : HoPoint (isSegalSpace_underSlice sW x),
      Gf.obj (Fa.obj r) = Gg.obj (Fb.obj r) := fun r => congrArg HoPoint.mk
    (congrArg (fun k => k.app (op ⦋0⦌) r.point)
      (isHomotopyPullback_underSlice_map sW sA sB sC h rfl rfl rfl hz (op ⦋0⦌)).w)
  have := subsingleton_hom_of_π₀_eq sC (isSegalSpace_underSlice sC z) eC eC'
  have e : (arrow wA.hom).map (underSlice.map f rfl) =
      (arrow wB.hom).map (underSlice.map g hz) := by
    rw [← arrow_map (hZ' := isSegalSpace_underSlice sC z),
      ← arrow_map (hZ' := isSegalSpace_underSlice sC z),
      ← arrow_eqToHom_comp_comp_eqToHom (sq r) (sq r').symm (Gg.map wB.hom)]
    exact congrArg arrow (Subsingleton.elim _ _)
  obtain ⟨u, hus, hut, hu₁, hu₂⟩ := HoArrow.exists_lift_of_cover
    (fun b => (isSegalSpace_underSlice sW x).1 b.unop.len)
    (fun b => (isSegalSpace_underSlice sA xA).1 b.unop.len)
    (fun b => (isSegalSpace_underSlice sB xB).1 b.unop.len)
    (fun b => (isSegalSpace_underSlice sC z).1 b.unop.len)
    (isHomotopyPullback_underSlice_map sW sA sB sC h rfl rfl rfl hz) r.point r'.point
    (arrow wA.hom) (arrow wB.hom) rfl rfl rfl rfl e
  obtain ⟨u, rfl⟩ := exists_arrow_eq (hZ := isSegalSpace_underSlice sW x) u hus hut
  have hu : IsIso u := by
    refine isIso_of_cover (isSegalSpace_underSlice sW x) (isSegalSpace_underSlice sA xA)
      (isSegalSpace_underSlice sB xB) (isSegalSpace_underSlice sC z)
      (isHomotopyPullback_underSlice_map sW sA sB sC h rfl rfl rfl hz) u ?_ ?_
    · rw [show (map _).map u = wA.hom from arrow_injective hu₁]
      infer_instance
    · rw [show (map _).map u = wB.hom from arrow_injective hu₂]
      infer_instance
  let u' : (⟨target r.point⟩ : HoPoint sW) ⟶ ⟨target r'.point⟩ :=
    (map (hZ' := sW) (forget W x)).map u
  have hu' : IsIso u' := Functor.map_isIso _ u
  have key : hom sW r.point ≫ u' = hom sW r'.point :=
    hom_comp_map_forget sW (isSegalSpace_underSlice sW x) u
  refine ⟨inv j ≫ u' ≫ j', IsIso.comp_isIso' inferInstance (IsIso.comp_isIso' hu' hj'), ?_⟩
  refine (congrArg (· ≫ _) ej.symm).trans (Eq.trans ?_ ej')
  rw [Category.assoc, IsIso.hom_inv_id_assoc]
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ j') key)

end HoPoint

end HigherCat
