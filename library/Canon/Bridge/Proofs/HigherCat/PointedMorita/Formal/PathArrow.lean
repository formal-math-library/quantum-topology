import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.Cover
import Canon.Lemmas.HigherCat.ConstantSegal
import Canon.Lemmas.HigherCat.LoopingPath

/-!
# Path arrows and gluing up to paths

The arrows of a simplicial space that come from paths of objects are the images of the arrows of
the constant simplicial space on level `0`. They form a class of isomorphisms closed under
composition, inverses and maps. Along a square of Segal spaces that is a homotopy pullback at
every level, two points whose images are joined by a path arrow come from a point of the corner
up to path arrows, compatibly with the given one.

## Main definitions and results

* `HigherCat.HoPoint.IsPath`: the path arrows.
* `HigherCat.HoPoint.exists_glue_of_cover`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

section Const

variable {K K' : SSet.{u}}

/-- The constant simplicial space on a simplicial set. -/
abbrev constSimplicialSpace (K : SSet.{u}) : SimplicialObject SSet.{u} :=
  (Functor.const SimplexCategoryᵒᵖ).obj K

/-- The map of constant simplicial spaces. -/
abbrev constSpaceMap (φ : K ⟶ K') : constSimplicialSpace K ⟶ constSimplicialSpace K' :=
  (Functor.const SimplexCategoryᵒᵖ).map φ

/-- In a constant simplicial space an arrow with one path on both sides is an identity. -/
theorem mk_pathPoint_eq_id (c x : K _⦋0⦌) (p : Δ[1] ⟶ K)
    (h₀ : intervalVertex 0 ≫ p = SSet.const c) (h₁ : intervalVertex 1 ≫ p = SSet.const x) :
    (⟨x, x, SSet.π₀.mk (SSet.yonedaEquiv
      (mapSpace.pathPoint (constSimplicialSpace K) c p p h₀ h₁ h₀ h₁))⟩ : HoArrow (constSimplicialSpace K)) =
      HoArrow.id x := by
  refine congrArg (fun w => (⟨x, x, w⟩ : HoArrow (constSimplicialSpace K))) ?_
  have h := π₀_mk_intervalVertex_comp (mapSpace.pathEdge (constSimplicialSpace K) p h₁) 0 1
  rw [mapSpace.vertex_one_comp_pathEdge] at h
  refine Eq.trans ?_ h
  exact congrArg (fun t => SSet.π₀.mk (SSet.yonedaEquiv t))
    (mapSpace.vertex_zero_comp_pathEdge (constSimplicialSpace K) p h₀ h₁).symm

/-- The start and end of paths induce bijections of the arrows of constant simplicial spaces. -/
theorem eq_of_map_ev_zero_eq [SSet.KanComplex K]
    (hP : IsSegalSpace (constSimplicialSpace (pathSpace K))) {P Q : HoPoint hP} (u v : P ⟶ Q)
    (h : (HoPoint.arrow u).map (constSpaceMap (pathSpace.ev K 0)) =
      (HoPoint.arrow v).map (constSpaceMap (pathSpace.ev K 0))) : u = v := by
  refine (mapSpace.bijective_mapπ₀_map (constSpaceMap (pathSpace.ev K 0))
    (fun _ => kanComplex_pathSpace K) (fun _ => ‹SSet.KanComplex K›)
    (fun _ => isWeakEquivalence_pathSpace_ev K 0) P.point Q.point).1 ?_
  exact eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2

variable [SSet.KanComplex K]

/-- An arrow of a constant simplicial space is the end of an arrow of paths that starts at a
constant path and has a trivial start. -/
theorem exists_arrow_pathSpace {x y : K _⦋0⦌} (e : SSet.π₀ (mapSpace (constSimplicialSpace K) x y)) :
    ∃ u : HoArrow (constSimplicialSpace (pathSpace K)),
      u.src = (pathSpace.const K).app (op ⦋0⦌) x ∧
      u.map (constSpaceMap (pathSpace.ev K 0)) = HoArrow.id x ∧
      u.map (constSpaceMap (pathSpace.ev K 1)) = ⟨x, y, e⟩ := by
  obtain ⟨f, rfl⟩ := SSet.π₀.mk_surjective e
  obtain ⟨c, p, q, hp₀, hp₁, hq₀, hq₁, hf⟩ :=
    mapSpace.exists_eq_pathPoint (constSimplicialSpace K) (SSet.yonedaEquiv.symm f)
  obtain rfl : f = SSet.yonedaEquiv (mapSpace.pathPoint (constSimplicialSpace K) c p q hp₀ hp₁ hq₀ hq₁) :=
    SSet.yonedaEquiv.symm_apply_eq.1 hf
  have := fibration_lift_pathSpace_ev K
  have hc : ∀ i, (SSet.const c : Δ[0] ⟶ K) ≫ pathSpace.const K ≫ pathSpace.ev K i = SSet.const c :=
    fun i => by rw [pathSpace.const_ev, Category.comp_id]
  obtain ⟨Γ, hΓ₀, hΓ⟩ := exists_path_lift (lift (pathSpace.ev K 0) (pathSpace.ev K 1))
    (SSet.const c ≫ pathSpace.const K) (lift p q)
    (by
      rw [comp_lift, comp_lift, hp₀, hq₀, Category.assoc, Category.assoc, hc 0, hc 1]
      rfl)
  have hΓ' := And.intro (congrArg (· ≫ fst K K) hΓ) (congrArg (· ≫ snd K K) hΓ)
  simp only [Category.assoc, lift_fst, lift_snd] at hΓ'
  obtain ⟨Q, hQ⟩ : ∃ Q, intervalVertex 1 ≫ Γ = SSet.const Q := ⟨_, eq_const_yonedaEquiv _⟩
  let s : (constSimplicialSpace (pathSpace K)) _⦋1⦌ _⦋0⦌ := (pathSpace.const K).app (op ⦋0⦌) c
  have hp₀' : intervalVertex 0 ≫ p ≫ pathSpace.const K = SSet.const s := by
    rw [← Category.assoc, hp₀, SSet.const_comp]
    rfl
  have hp₁' : intervalVertex 1 ≫ p ≫ pathSpace.const K =
      SSet.const ((pathSpace.const K).app (op ⦋0⦌) x) := by
    rw [← Category.assoc, hp₁, SSet.const_comp]
  have hq₀' : intervalVertex 0 ≫ Γ = SSet.const s := hΓ₀.trans (SSet.const_comp _ _)
  have hev : ∀ (i : Fin 2) (z : K _⦋0⦌),
      (pathSpace.ev K i).app (op ⦋0⦌) ((pathSpace.const K).app (op ⦋0⦌) z) = z := fun i z =>
    congrArg (fun k => k.app (op ⦋0⦌) z) (pathSpace.const_ev K i)
  have hy : (pathSpace.ev K 1).app (op ⦋0⦌) Q = y := by
    refine eq_of_const_eq ?_
    rw [← SSet.const_comp, ← hQ, Category.assoc, hΓ'.2, hq₁]
  have hx : (pathSpace.ev K 0).app (op ⦋0⦌) Q = x := by
    refine eq_of_const_eq ?_
    rw [← SSet.const_comp, ← hQ, Category.assoc, hΓ'.1, hp₁]
  refine ⟨⟨_, Q, SSet.π₀.mk (SSet.yonedaEquiv
    (mapSpace.pathPoint (constSimplicialSpace (pathSpace K)) s (p ≫ pathSpace.const K) Γ hp₀' hp₁' hq₀'
      hQ))⟩, rfl, ?_, ?_⟩
  · refine (HoArrow.map_mk_pathPoint (constSpaceMap (pathSpace.ev K 0)) (hev 0 x) hx s _ _ _ _ _
      _).trans ((congrArg (fun k => (⟨x, x, SSet.π₀.mk (SSet.yonedaEquiv k)⟩ :
        HoArrow (constSimplicialSpace K))) ?_).trans (mk_pathPoint_eq_id c x p hp₀ hp₁))
    exact mapSpace.pathPoint_ext (hev 0 c)
      ((Category.assoc _ _ _).trans ((congrArg (p ≫ ·) (pathSpace.const_ev K 0)).trans
        (Category.comp_id _))) hΓ'.1 _ _ _ _ _ _ _ _
  · refine (HoArrow.map_mk_pathPoint (constSpaceMap (pathSpace.ev K 1)) (hev 1 x) hy s _ _ _ _ _
      _).trans (congrArg (fun k => (⟨x, y, SSet.π₀.mk (SSet.yonedaEquiv k)⟩ :
        HoArrow (constSimplicialSpace K))) ?_)
    exact mapSpace.pathPoint_ext (hev 1 c)
      ((Category.assoc _ _ _).trans ((congrArg (p ≫ ·) (pathSpace.const_ev K 1)).trans
        (Category.comp_id _))) hΓ'.2 _ _ _ _ _ _ _ _

end Const

/-- The map into a simplicial space from the constant one on its level `0`. -/
def constMap (Z : SimplicialObject SSet.{u}) : constSimplicialSpace (Z _⦋0⦌) ⟶ Z where
  app k := Z.map (SimplexCategory.const k.unop ⦋0⦌ 0).op
  naturality k l φ := by
    change 𝟙 _ ≫ _ = _
    rw [Category.id_comp, ← Functor.map_comp, ← Quiver.Hom.op_unop φ, ← op_comp,
      Subsingleton.elim (φ.unop ≫ SimplexCategory.const k.unop ⦋0⦌ 0)
        (SimplexCategory.const l.unop ⦋0⦌ 0)]

/-- At level `0` the map from the constant simplicial space is the identity. -/
theorem constMap_app_zero (Z : SimplicialObject SSet.{u}) :
    (constMap Z).app (op ⦋0⦌) = 𝟙 _ := by
  change Z.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op = _
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _, op_id, Z.map_id]
  rfl

/-- The map from the constant simplicial space fixes the points. -/
theorem constMap_app_zero_apply (Z : SimplicialObject SSet.{u}) (x : (Z _⦋0⦌) _⦋0⦌) :
    ((constMap Z).app (op ⦋0⦌)).app (op ⦋0⦌) x = x :=
  congrArg (fun k => k.app (op ⦋0⦌) x) (constMap_app_zero Z)

/-- The maps from the constant simplicial spaces are natural. -/
theorem constMap_naturality {Z Z' : SimplicialObject SSet.{u}} (φ : Z ⟶ Z') :
    constSpaceMap (φ.app (op ⦋0⦌)) ≫ constMap Z' = constMap Z ≫ φ :=
  NatTrans.ext (funext fun _ => (φ.naturality _).symm)

namespace HoPoint

variable {Z Z' : SimplicialObject SSet.{u}} {hZ : IsSegalSpace Z} {hZ' : IsSegalSpace Z'}

/-- Arrows which come from paths of objects. -/
def IsPath {p q : HoPoint hZ} (f : p ⟶ q) : Prop :=
  ∃ g : HoArrow (constSimplicialSpace (Z _⦋0⦌)),
    g.src = p.point ∧ g.tgt = q.point ∧ g.map (constMap Z) = arrow f

/-- An arrow of the constant simplicial space on level `0` gives a path arrow. -/
theorem exists_isPath (g : HoArrow (constSimplicialSpace (Z _⦋0⦌))) {p q : HoPoint hZ}
    (hs : g.src = p.point) (ht : g.tgt = q.point) :
    ∃ f : p ⟶ q, arrow f = g.map (constMap Z) ∧ IsPath f := by
  obtain ⟨f, hf⟩ := exists_arrow_eq (hZ := hZ) (g.map (constMap Z)) (p := p) (q := q)
    ((constMap_app_zero_apply Z _).trans hs) ((constMap_app_zero_apply Z _).trans ht)
  exact ⟨f, hf, g, hs, ht, hf.symm⟩

/-- The identity is a path arrow. -/
theorem isPath_id (p : HoPoint hZ) : IsPath (𝟙 p) :=
  ⟨HoArrow.id p.point, rfl, rfl, by
    rw [HoArrow.map_id_arrow, arrow_id, constMap_app_zero_apply]⟩

/-- Composites of path arrows are path arrows. -/
theorem IsPath.comp {p q r : HoPoint hZ} {f : p ⟶ q} {g : q ⟶ r} (hf : IsPath f)
    (hg : IsPath g) : IsPath (f ≫ g) := by
  obtain ⟨f', hfs, hft, hf'⟩ := hf
  obtain ⟨g', hgs, hgt, hg'⟩ := hg
  have := hZ.1 0
  let hK : IsSegalSpace (constSimplicialSpace (Z _⦋0⦌)) := isSegalSpace_const _
  obtain ⟨a, rfl⟩ := exists_arrow_eq (hZ := hK) f' (p := ⟨p.point⟩) (q := ⟨q.point⟩) hfs hft
  obtain ⟨b, rfl⟩ := exists_arrow_eq (hZ := hK) g' (p := ⟨q.point⟩) (q := ⟨r.point⟩) hgs hgt
  obtain ⟨c, hc, -⟩ := exists_isPath (hZ := hZ) (arrow (a ≫ b)) (p := p) (q := r) rfl rfl
  have h := (isComposite_arrow a b).map (constMap Z)
  rw [hf', hg', ← hc, isComposite_arrow_iff] at h
  exact ⟨arrow (a ≫ b), rfl, rfl, by rw [h, hc]⟩

/-- Every arrow of a constant simplicial space is invertible. -/
theorem isIso_constSpace {K : SSet.{u}} {hK : IsSegalSpace (constSimplicialSpace K)} {p q : HoPoint hK}
    (f : p ⟶ q) : IsIso f := by
  obtain ⟨f, rfl⟩ := SSet.π₀.mk_surjective f
  obtain ⟨a, P, Q, hP₀, hP₁, hQ₀, hQ₁, hf⟩ :=
    mapSpace.exists_eq_pathPoint (constSimplicialSpace K) (SSet.yonedaEquiv.symm f)
  obtain rfl : f = SSet.yonedaEquiv (mapSpace.pathPoint (constSimplicialSpace K) a P Q hP₀ hP₁ hQ₀ hQ₁) :=
    SSet.yonedaEquiv.symm_apply_eq.1 hf
  obtain ⟨⟨v, hv⟩, ⟨v', hv'⟩⟩ := (isInvertible_iff_pathPoint _ hK.1 a P Q hP₀ hP₁ hQ₀ hQ₁).1
    (isInvertible_const K a)
  exact (isIso_iff _).2
    ⟨⟨⟨q.point, p.point, v⟩, _, _, _, _, _, _, hv, rfl, rfl, rfl⟩,
      ⟨⟨q.point, p.point, v'⟩, _, _, _, _, _, _, hv', rfl, rfl, rfl⟩⟩

/-- A path arrow has an inverse which is a path arrow. -/
theorem IsPath.exists_inverse {p q : HoPoint hZ} {f : p ⟶ q} (hf : IsPath f) :
    ∃ g : q ⟶ p, IsPath g ∧ f ≫ g = 𝟙 p ∧ g ≫ f = 𝟙 q := by
  obtain ⟨f', hfs, hft, hf'⟩ := hf
  have := hZ.1 0
  let hK : IsSegalSpace (constSimplicialSpace (Z _⦋0⦌)) := isSegalSpace_const _
  obtain ⟨a, rfl⟩ := exists_arrow_eq (hZ := hK) f' (p := ⟨p.point⟩) (q := ⟨q.point⟩) hfs hft
  have := isIso_constSpace a
  obtain ⟨g, hg, hg'⟩ := exists_isPath (hZ := hZ) (arrow (inv a)) (p := q) (q := p) rfl rfl
  have h₁ := (isComposite_arrow a (inv a)).map (constMap Z)
  have h₂ := (isComposite_arrow (inv a) a).map (constMap Z)
  rw [IsIso.hom_inv_id, arrow_id, HoArrow.map_id_arrow, constMap_app_zero_apply, hf', ← hg,
    ← arrow_id (hZ := hZ), isComposite_arrow_iff] at h₁
  rw [IsIso.inv_hom_id, arrow_id, HoArrow.map_id_arrow, constMap_app_zero_apply, hf', ← hg,
    ← arrow_id (hZ := hZ), isComposite_arrow_iff] at h₂
  exact ⟨g, hg', h₁, h₂⟩

/-- A path arrow is invertible. -/
theorem IsPath.isIso {p q : HoPoint hZ} {f : p ⟶ q} (hf : IsPath f) : IsIso f :=
  have ⟨g, _, h₁, h₂⟩ := hf.exists_inverse
  ⟨g, h₁, h₂⟩

/-- The inverse of a path arrow is a path arrow. -/
theorem IsPath.inv {p q : HoPoint hZ} {f : p ⟶ q} [IsIso f] (hf : IsPath f) :
    IsPath (CategoryTheory.inv f) := by
  obtain ⟨g, hg, h₁, -⟩ := hf.exists_inverse
  rwa [IsIso.inv_eq_of_hom_inv_id h₁]

/-- Maps preserve path arrows. -/
theorem IsPath.map (φ : Z ⟶ Z') {p q : HoPoint hZ} {f : p ⟶ q} (hf : IsPath f) :
    IsPath ((HoPoint.map (hZ' := hZ') φ).map f) := by
  obtain ⟨g, hs, ht, hg⟩ := hf
  refine ⟨g.map (constSpaceMap (φ.app (op ⦋0⦌))), ?_, ?_, ?_⟩
  · exact congrArg ((φ.app (op ⦋0⦌)).app (op ⦋0⦌)) hs
  · exact congrArg ((φ.app (op ⦋0⦌)).app (op ⦋0⦌)) ht
  · rw [HoArrow.map_map, constMap_naturality, ← HoArrow.map_map, hg, arrow_map]

/-- Identifications of objects are path arrows. -/
theorem isPath_eqToHom {p q : HoPoint hZ} (h : p = q) : IsPath (eqToHom h) := by
  subst h
  exact isPath_id p

section Glue

variable {W A B C : SimplicialObject SSet.{u}} {da : W ⟶ A} {db : W ⟶ B} {f : A ⟶ C} {g : B ⟶ C}
  (sW : IsSegalSpace W) (sA : IsSegalSpace A) (sB : IsSegalSpace B) (sC : IsSegalSpace C)
  (h : ∀ b, IsHomotopyPullback (da.app b) (db.app b) (f.app b) (g.app b))

include h in
/-- Points of the sides whose images are joined by a path arrow come from a point of the corner
up to path arrows, compatibly with the given one. -/
theorem exists_glue_of_cover (a : HoPoint sA) (b : HoPoint sB)
    (e : (map (hZ' := sC) f).obj a ⟶ (map (hZ' := sC) g).obj b) (he : IsPath e) :
    ∃ (z : HoPoint sW) (i : (map (hZ' := sA) da).obj z ⟶ a)
      (j : (map (hZ' := sB) db).obj z ⟶ b) (k : (map (hZ' := sC) f).obj
        ((map (hZ' := sA) da).obj z) = (map g).obj ((map (hZ' := sB) db).obj z)),
      IsPath i ∧ IsPath j ∧ (map f).map i ≫ e = eqToHom k ≫ (map g).map j := by
  obtain ⟨⟨x, y, c⟩, hs, ht, he'⟩ := he
  have := sW.1 0
  have := sA.1 0
  have := sB.1 0
  have := sC.1 0
  let f₀ := f.app (op ⦋0⦌)
  let g₀ := g.app (op ⦋0⦌)
  obtain rfl : x = f₀.app (op ⦋0⦌) a.point := hs
  obtain rfl : y = g₀.app (op ⦋0⦌) b.point := ht
  -- the given arrow is the end of an arrow of paths
  obtain ⟨u, hus, hu₀, hu₁⟩ := exists_arrow_pathSpace c
  have hq : ∀ i : Fin 2, ∀ v : HoArrow (constSimplicialSpace (pathSpace (C _⦋0⦌))),
      (v.map (constSpaceMap (pathSpace.ev _ i))).tgt = (pathSpace.ev _ i).app (op ⦋0⦌) v.tgt :=
    fun _ _ => rfl
  let π : Δ[0] ⟶ hoPullback f₀ g₀ := hoPullback.mk (SSet.const a.point) (SSet.const b.point)
    (SSet.const u.tgt)
    (by rw [SSet.const_comp, SSet.const_comp, ← hq 0, hu₀]; rfl)
    (by rw [SSet.const_comp, SSet.const_comp, ← hq 1, hu₁]; rfl)
  -- it lifts to the corner
  have w := h (op ⦋0⦌)
  let L := hoPullback.lift w.w
  obtain ⟨t, ht'⟩ := w.isWeakEquivalence_lift.bijective_mapπ₀.2
    (SSet.π₀.mk (SSet.yonedaEquiv π))
  obtain ⟨s, rfl⟩ := SSet.π₀.mk_surjective t
  rw [SSet.mapπ₀_mk] at ht'
  let z : HoPoint sW := ⟨s⟩
  have := kanComplex_hoPullback f₀ g₀
  let hP : IsSegalSpace (constSimplicialSpace (hoPullback f₀ g₀)) := isSegalSpace_const _
  have := kanComplex_pathSpace (C _⦋0⦌)
  let hQ : IsSegalSpace (constSimplicialSpace (pathSpace (C _⦋0⦌))) := isSegalSpace_const _
  let hK : IsSegalSpace (constSimplicialSpace (C _⦋0⦌)) := isSegalSpace_const _
  obtain ⟨v⟩ := nonempty_iso_of_π₀_eq (hZ := hP) (p := ⟨L.app (op ⦋0⦌) s⟩)
    (q := ⟨SSet.yonedaEquiv π⟩) ht'
  let vA := (arrow v.hom).map (constSpaceMap (hoPullback.fst f₀ g₀))
  let vB := (arrow v.hom).map (constSpaceMap (hoPullback.snd f₀ g₀))
  have π₁ : (hoPullback.fst f₀ g₀).app (op ⦋0⦌) (SSet.yonedaEquiv π) = a.point :=
    (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv
      (hoPullback.mk_fst _ _ _ _ _)).trans (SSet.yonedaEquiv_const _))
  have π₂ : (hoPullback.snd f₀ g₀).app (op ⦋0⦌) (SSet.yonedaEquiv π) = b.point :=
    (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv
      (hoPullback.mk_snd _ _ _ _ _)).trans (SSet.yonedaEquiv_const _))
  have π₃ : (hoPullback.path f₀ g₀).app (op ⦋0⦌) (SSet.yonedaEquiv π) = u.tgt :=
    (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv
      (hoPullback.mk_path _ _ _ _ _)).trans (SSet.yonedaEquiv_const _))
  have L₁ : (hoPullback.fst f₀ g₀).app (op ⦋0⦌) (L.app (op ⦋0⦌) s) =
      ((map (hZ' := sA) da).obj z).point :=
    congrArg (fun k => k.app (op ⦋0⦌) s) (hoPullback.lift_fst w.w)
  have L₂ : (hoPullback.snd f₀ g₀).app (op ⦋0⦌) (L.app (op ⦋0⦌) s) =
      ((map (hZ' := sB) db).obj z).point :=
    congrArg (fun k => k.app (op ⦋0⦌) s) (hoPullback.lift_snd w.w)
  let c₀ : (C _⦋0⦌) _⦋0⦌ := f₀.app (op ⦋0⦌) ((da.app (op ⦋0⦌)).app (op ⦋0⦌) s)
  have L₃ : (hoPullback.path f₀ g₀).app (op ⦋0⦌) (L.app (op ⦋0⦌) s) =
      (pathSpace.const _).app (op ⦋0⦌) c₀ :=
    congrArg (fun k => k.app (op ⦋0⦌) s) (hoPullback.lift_path w.w)
  obtain ⟨i, hi, hi'⟩ := exists_isPath (hZ := sA) vA (p := (map da).obj z) (q := a) L₁ π₁
  obtain ⟨j, hj, hj'⟩ := exists_isPath (hZ := sB) vB (p := (map db).obj z) (q := b) L₂ π₂
  have k : (map (hZ' := sC) f).obj ((map (hZ' := sA) da).obj z) =
      (map g).obj ((map (hZ' := sB) db).obj z) :=
    congrArg HoPoint.mk (congrArg (fun k => k.app (op ⦋0⦌) s) w.w)
  refine ⟨z, i, j, k, hi', hj', ?_⟩
  -- the two images of the arrow of paths
  let σ := map (hZ := hK) (hZ' := hQ) (constSpaceMap (pathSpace.const _))
  obtain ⟨γ, hγ⟩ := exists_arrow_eq (hZ := hQ)
    ((arrow v.hom).map (constSpaceMap (hoPullback.path f₀ g₀)))
    (p := σ.obj ⟨c₀⟩) (q := ⟨u.tgt⟩) L₃ π₃
  obtain ⟨u', hu'⟩ := exists_arrow_eq (hZ := hQ) u
    (p := σ.obj ⟨f₀.app (op ⦋0⦌) a.point⟩) (q := ⟨u.tgt⟩) hus rfl
  have γ₀ : (arrow γ).map (constSpaceMap (pathSpace.ev _ 0)) =
      vA.map (constSpaceMap f₀) := by
    rw [hγ, HoArrow.map_map, HoArrow.map_map, ← Functor.map_comp, ← Functor.map_comp,
      ← hoPullback.condition₀]
  have γ₁ : (arrow γ).map (constSpaceMap (pathSpace.ev _ 1)) =
      vB.map (constSpaceMap g₀) := by
    rw [hγ, HoArrow.map_map, HoArrow.map_map, ← Functor.map_comp, ← Functor.map_comp,
      ← hoPullback.condition₁]
  obtain ⟨α, hα⟩ := exists_arrow_eq (hZ := hK) (vA.map (constSpaceMap f₀)) (p := ⟨c₀⟩)
    (q := ⟨f₀.app (op ⦋0⦌) a.point⟩) (congrArg (f₀.app (op ⦋0⦌)) L₁)
    (congrArg (f₀.app (op ⦋0⦌)) π₁)
  have hσ : ∀ i, (arrow (σ.map α)).map (constSpaceMap (pathSpace.ev _ i)) = arrow α := fun i => by
    rw [arrow_map, HoArrow.map_map, ← Functor.map_comp, pathSpace.const_ev,
      CategoryTheory.Functor.map_id]
    exact map_id_arrow_eq _
  have hγu : γ = σ.map α ≫ u' := by
    refine eq_of_map_ev_zero_eq hQ _ _ ?_
    have hc := (isComposite_arrow (σ.map α) u').map (constSpaceMap (pathSpace.ev _ 0))
    rw [hσ, hu', hu₀, ← arrow_id (hZ := hK) ⟨_⟩] at hc
    obtain ⟨d, hd⟩ := exists_arrow_eq (hZ := hK)
      ((arrow (σ.map α ≫ u')).map (constSpaceMap (pathSpace.ev _ 0))) (p := ⟨c₀⟩)
      (q := ⟨f₀.app (op ⦋0⦌) a.point⟩) hc.endpoints.2.1 hc.endpoints.2.2
    rw [← hd, isComposite_arrow_iff, Category.comp_id] at hc
    rw [← hd, ← hc, hα, γ₀]
  have key := ((isComposite_arrow (σ.map α) u').map (constSpaceMap (pathSpace.ev _ 1))).map
    (constMap C)
  rw [← hγu, γ₁, hσ, hα, hu', hu₁, he'] at key
  have eA : (vA.map (constSpaceMap f₀)).map (constMap C) = (vA.map (constMap A)).map f :=
    (HoArrow.map_map _ _ _).trans ((congrArg vA.map (constMap_naturality f)).trans
      (HoArrow.map_map _ _ _).symm)
  have eB : (vB.map (constSpaceMap g₀)).map (constMap C) = (vB.map (constMap B)).map g :=
    (HoArrow.map_map _ _ _).trans ((congrArg vB.map (constMap_naturality g)).trans
      (HoArrow.map_map _ _ _).symm)
  rw [eA, eB, ← hi, ← hj, ← arrow_map (hZ' := sC), ← arrow_map (hZ' := sC)] at key
  have hk : arrow ((map (hZ' := sC) g).map j) =
      arrow (eqToHom k ≫ (map (hZ' := sC) g).map j) := by
    simpa using (arrow_eqToHom_comp_comp_eqToHom k rfl ((map (hZ' := sC) g).map j)).symm
  rw [hk, isComposite_arrow_iff] at key
  exact key

end Glue

end HoPoint

end HigherCat
