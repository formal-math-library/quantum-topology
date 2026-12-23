import Canon.Bridge.Proofs.HigherCat.Duals.Reflect
import Canon.Bridge.Proofs.HigherCat.InvertibleEdge
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.DegenerateFaces
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.HoPoint
import Canon.Lemmas.HigherCat.Suspension

/-!
# Squares of Segal spaces that are homotopy pullbacks at every level

For a commuting square of Segal spaces that is a homotopy pullback at every level, points and
arrows of two sides that agree in the base come from the corner, up to paths for points, and an
arrow of the corner is invertible as soon as its two images are.  The corner need not be the
pullback of the homotopy categories: the arrow is not unique.

## Main results

* `HigherCat.exists_point_of_cover`, `HigherCat.HoArrow.exists_lift_of_cover`
* `HigherCat.HoPoint.isIso_of_cover`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

variable {W A B C : SimplicialObject SSet.{u}} {da : W ⟶ A} {db : W ⟶ B} {f : A ⟶ C} {g : B ⟶ C}

/-- The comparison of a square with the levelwise homotopy fibre product. -/
theorem hoPullbackFunctor.lift_comp_fst (h : da ≫ f = db ≫ g) :
    hoPullbackFunctor.lift h ≫ hoPullbackFunctor.fst f g = da :=
  NatTrans.ext (funext fun b =>
    hoPullback.lift_fst (by rw [← NatTrans.comp_app, h, NatTrans.comp_app]))

/-- The comparison of a square with the levelwise homotopy fibre product, on the second side. -/
theorem hoPullbackFunctor.lift_comp_snd (h : da ≫ f = db ≫ g) :
    hoPullbackFunctor.lift h ≫ hoPullbackFunctor.snd f g = db :=
  NatTrans.ext (funext fun b =>
    hoPullback.lift_snd (by rw [← NatTrans.comp_app, h, NatTrans.comp_app]))

/-- A point of the corner goes to the pair of its images with the constant path. -/
theorem hoPullbackFunctor.lift_app_eq_pairPoint (h : da ≫ f = db ≫ g) (r : (W _⦋0⦌) _⦋0⦌)
    {x : (A _⦋0⦌) _⦋0⦌} {y : (B _⦋0⦌) _⦋0⦌} (hx : x = (da.app (op ⦋0⦌)).app (op ⦋0⦌) r)
    (hy : y = (db.app (op ⦋0⦌)).app (op ⦋0⦌) r)
    (e : (f.app (op ⦋0⦌)).app (op ⦋0⦌) x = (g.app (op ⦋0⦌)).app (op ⦋0⦌) y) :
    hoPullbackFunctor.pairPoint f g e =
      ((hoPullbackFunctor.lift h).app (op ⦋0⦌)).app (op ⦋0⦌) r := by
  subst hx hy
  refine Eq.trans ?_ ((SSet.yonedaEquiv_comp (SSet.const r) _).trans
    (congrArg (((hoPullbackFunctor.lift h).app (op ⦋0⦌)).app (op ⦋0⦌)) (SSet.yonedaEquiv_const r)))
  refine congrArg SSet.yonedaEquiv (Eq.symm ?_)
  exact (hoPullback.comp_lift (by rw [← NatTrans.comp_app, h, NatTrans.comp_app]) _).trans
    (hoPullback.lift_congr _ (SSet.const_comp _ _) (SSet.const_comp _ _))

section Cover

variable (hW : ∀ b, SSet.KanComplex (W.obj b)) (hA : ∀ b, SSet.KanComplex (A.obj b))
  (hB : ∀ b, SSet.KanComplex (B.obj b)) (hC : ∀ b, SSet.KanComplex (C.obj b))
  (h : ∀ b, IsHomotopyPullback (da.app b) (db.app b) (f.app b) (g.app b))

include h in
/-- A square that is a homotopy pullback at every level commutes. -/
theorem comp_eq_of_cover : da ≫ f = db ≫ g := NatTrans.ext (funext fun b => (h b).w)

include hA hB hC h in
/-- The comparison of a square that is a homotopy pullback at every level is a levelwise weak
equivalence. -/
theorem isWeakEquivalence_lift_of_cover (b : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence ((hoPullbackFunctor.lift (comp_eq_of_cover h)).app b) := by
  have := hA b
  have := hB b
  have := hC b
  exact (h b).isWeakEquivalence_lift

include hA hB hC h in
/-- Points of the two sides with images in one path component of the base are, up to paths, the
images of a point of the corner. -/
theorem exists_point_of_cover (a : (A _⦋0⦌) _⦋0⦌) (b : (B _⦋0⦌) _⦋0⦌)
    (e : SSet.π₀.mk ((f.app (op ⦋0⦌)).app (op ⦋0⦌) a) =
      SSet.π₀.mk ((g.app (op ⦋0⦌)).app (op ⦋0⦌) b)) :
    ∃ s : (W _⦋0⦌) _⦋0⦌,
      SSet.π₀.mk ((da.app (op ⦋0⦌)).app (op ⦋0⦌) s) = SSet.π₀.mk a ∧
        SSet.π₀.mk ((db.app (op ⦋0⦌)).app (op ⦋0⦌) s) = SSet.π₀.mk b := by
  have := hC (op ⦋0⦌)
  obtain ⟨P, hP₁, hP₂⟩ := hoPullback.exists_app_fst_eq_of_π₀_mk_eq
    (f := f.app (op ⦋0⦌)) (g := g.app (op ⦋0⦌)) a b e
  obtain ⟨c, hc⟩ :=
    (isWeakEquivalence_lift_of_cover hA hB hC h (op ⦋0⦌)).bijective_mapπ₀.2 (SSet.π₀.mk P)
  obtain ⟨s, rfl⟩ := SSet.π₀.mk_surjective c
  rw [SSet.mapπ₀_mk] at hc
  refine ⟨s, ?_, ?_⟩
  · rw [← hP₁, ← hoPullbackFunctor.lift_comp_fst (comp_eq_of_cover h)]
    exact Bridge.π₀_mk_app_eq ((hoPullbackFunctor.fst f g).app (op ⦋0⦌)) hc
  · rw [← hP₂, ← hoPullbackFunctor.lift_comp_snd (comp_eq_of_cover h)]
    exact Bridge.π₀_mk_app_eq ((hoPullbackFunctor.snd f g).app (op ⦋0⦌)) hc

include hW hA hB hC h in
/-- Two arrows of the sides with the same image in the base, between the images of two points of
the corner, are the images of an arrow between the two points. -/
theorem HoArrow.exists_lift_of_cover (s t : (W _⦋0⦌) _⦋0⦌) (α : HoArrow A) (β : HoArrow B)
    (hαs : α.src = (da.app (op ⦋0⦌)).app (op ⦋0⦌) s)
    (hαt : α.tgt = (da.app (op ⦋0⦌)).app (op ⦋0⦌) t)
    (hβs : β.src = (db.app (op ⦋0⦌)).app (op ⦋0⦌) s)
    (hβt : β.tgt = (db.app (op ⦋0⦌)).app (op ⦋0⦌) t) (e : α.map f = β.map g) :
    ∃ u : HoArrow W, u.src = s ∧ u.tgt = t ∧ u.map da = α ∧ u.map db = β := by
  have := hC (op ⦋0⦌)
  have := hC (op ⦋1⦌)
  obtain ⟨hs, ht, γ, hγs, hγt, hγ₁, hγ₂⟩ := HoArrow.exists_arrow_over f g α β e
  have hK : ∀ b, SSet.KanComplex ((hoPullbackFunctor f g).obj b) := fun b => by
    have := hA b
    have := hB b
    have := hC b
    exact kanComplex_hoPullback _ _
  obtain ⟨u, hus, hut, hu⟩ := HoArrow.exists_lift (hoPullbackFunctor.lift (comp_eq_of_cover h))
    hW hK (isWeakEquivalence_lift_of_cover hA hB hC h) γ
    (hγs.trans (hoPullbackFunctor.lift_app_eq_pairPoint _ s hαs hβs hs))
    (hγt.trans (hoPullbackFunctor.lift_app_eq_pairPoint _ t hαt hβt ht))
  refine ⟨u, hus, hut, ?_, ?_⟩
  · rw [← hoPullbackFunctor.lift_comp_fst (comp_eq_of_cover h), ← HoArrow.map_map, hu, hγ₁]
  · rw [← hoPullbackFunctor.lift_comp_snd (comp_eq_of_cover h), ← HoArrow.map_map, hu, hγ₂]

end Cover

/-- The edge of a class of arrows with trivial image is, up to a path, degenerate. -/
theorem π₀_mk_eq_σ_of_map_eq_id {X : SimplicialObject SSet.{u}} (φ : X ⟶ A)
    {x : (X _⦋0⦌) _⦋0⦌} {z : (A _⦋0⦌) _⦋0⦌} (a : (X _⦋1⦌) _⦋0⦌) (p q : Δ[1] ⟶ X _⦋0⦌)
    (hp₀ : intervalVertex 0 ≫ p = SSet.const (edgeSource X a))
    (hp₁ : intervalVertex 1 ≫ p = SSet.const x)
    (hq₀ : intervalVertex 0 ≫ q = SSet.const (edgeTarget X a))
    (hq₁ : intervalVertex 1 ≫ q = SSet.const x)
    (h : HoArrow.map φ ⟨x, x, SSet.π₀.mk (SSet.yonedaEquiv
      (mapSpace.pathPoint X a p q hp₀ hp₁ hq₀ hq₁))⟩ = HoArrow.id z) :
    SSet.π₀.mk ((φ.app (op ⦋1⦌)).app (op ⦋0⦌) a) = SSet.π₀.mk ((A.σ 0).app (op ⦋0⦌) z) := by
  have key := congrArg (fun u : HoArrow A => SSet.mapπ₀ (hoPullback.fst _ _) u.2.2) h
  simp only [HoArrow.id] at key
  rw [HoArrow.map_mk_pathPoint φ rfl rfl] at key
  have e : (hoPullback.fst _ _).app (op ⦋0⦌) (SSet.yonedaEquiv (mapSpace.pathPoint A
      ((φ.app (op ⦋1⦌)).app (op ⦋0⦌) a) (p ≫ φ.app (op ⦋0⦌)) (q ≫ φ.app (op ⦋0⦌))
      (x := (φ.app (op ⦋0⦌)).app (op ⦋0⦌) x) (y := (φ.app (op ⦋0⦌)).app (op ⦋0⦌) x)
      (by rw [reassoc_of% hp₀, SSet.const_comp, edgeSource_map])
      (by rw [reassoc_of% hp₁, SSet.const_comp])
      (by rw [reassoc_of% hq₀, SSet.const_comp, edgeTarget_map])
      (by rw [reassoc_of% hq₁, SSet.const_comp]))) = (φ.app (op ⦋1⦌)).app (op ⦋0⦌) a :=
    (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv (hoPullback.mk_fst _ _ _ _ _)).trans (SSet.yonedaEquiv_const _))
  exact (congrArg SSet.π₀.mk e.symm).trans (((SSet.mapπ₀_mk _ _).symm.trans
    (key.trans (SSet.mapπ₀_mk _ _))).trans (congrArg SSet.π₀.mk (Bridge.fst_app_idPoint z)))

namespace HoPoint

/-- An endomorphism of a levelwise homotopy fibre product of Segal spaces with trivial
projections is invertible. -/
theorem isIso_of_map_fst_snd (sA : IsSegalSpace A) (sB : IsSegalSpace B) (sC : IsSegalSpace C)
    (sP : IsSegalSpace (hoPullbackFunctor f g)) {p : HoPoint sP} (u : p ⟶ p)
    (h₁ : (map (hZ' := sA) (hoPullbackFunctor.fst f g)).map u = 𝟙 _)
    (h₂ : (map (hZ' := sB) (hoPullbackFunctor.snd f g)).map u = 𝟙 _) : IsIso u := by
  obtain ⟨c, rfl⟩ := SSet.π₀.mk_surjective u
  obtain ⟨a, P, Q, hP₀, hP₁, hQ₀, hQ₁, hc⟩ :=
    mapSpace.exists_eq_pathPoint _ (SSet.yonedaEquiv.symm c)
  obtain rfl : c = SSet.yonedaEquiv (mapSpace.pathPoint _ a P Q hP₀ hP₁ hQ₀ hQ₁) :=
    SSet.yonedaEquiv.symm_apply_eq.1 hc
  have ha : IsInvertible _ a := by
    have k₁ := π₀_mk_eq_σ_of_map_eq_id (hoPullbackFunctor.fst f g) a P Q hP₀ hP₁ hQ₀ hQ₁
      (congrArg arrow h₁)
    have k₂ := π₀_mk_eq_σ_of_map_eq_id (hoPullbackFunctor.snd f g) a P Q hP₀ hP₁ hQ₀ hQ₁
      (congrArg arrow h₂)
    constructor
    · obtain ⟨t, z, t₂, t₁⟩ := exists_triangle_over_degenerate f g sA.1 sB.1 sC.1 2
        (sC.subsingleton_π₀_faces 2 (by decide)) a _ _ k₁ k₂
      exact Bridge.exists_rightInverse_of_triangle sP.1 a t z t₂ t₁
    · obtain ⟨t, z, t₀, t₁⟩ := exists_triangle_over_degenerate f g sA.1 sB.1 sC.1 0
        (sC.subsingleton_π₀_faces 0 (by decide)) a _ _ k₁ k₂
      exact Bridge.exists_leftInverse_of_triangle sP.1 a t z t₀ t₁
  obtain ⟨⟨v, hv⟩, ⟨v', hv'⟩⟩ :=
    (isInvertible_iff_pathPoint _ sP.1 a P Q hP₀ hP₁ hQ₀ hQ₁).1 ha
  exact (isIso_iff _).2
    ⟨⟨⟨p.point, p.point, v⟩, _, _, _, _, _, _, hv, rfl, rfl, rfl⟩,
      ⟨⟨p.point, p.point, v'⟩, _, _, _, _, _, _, hv', rfl, rfl, rfl⟩⟩

/-- Identifications of the ends do not change the arrow of a morphism. -/
theorem arrow_eqToHom_comp_comp_eqToHom {Z : SimplicialObject SSet.{u}} {hZ : IsSegalSpace Z}
    {p q p' q' : HoPoint hZ} (hp : p' = p) (hq : q = q') (v : p ⟶ q) :
    arrow (eqToHom hp ≫ v ≫ eqToHom hq) = arrow v := by
  subst hp hq
  simp

variable (sW : IsSegalSpace W) (sA : IsSegalSpace A) (sB : IsSegalSpace B) (sC : IsSegalSpace C)
  (h : ∀ b, IsHomotopyPullback (da.app b) (db.app b) (f.app b) (g.app b))

include sC h in
/-- An endomorphism of the corner with trivial images is invertible. -/
theorem isIso_of_cover_of_eq_id {p : HoPoint sW} (u : p ⟶ p)
    (h₁ : (map (hZ' := sA) da).map u = 𝟙 _) (h₂ : (map (hZ' := sB) db).map u = 𝟙 _) :
    IsIso u := by
  let sP := isSegalSpace_hoPullbackFunctor f g sA sC sB
  let L := map (hZ := sW) (hZ' := sP) (hoPullbackFunctor.lift (comp_eq_of_cover h))
  have hL : ∀ x y : HoPoint sW, Function.Bijective (L.map : (x ⟶ y) → _) := fun x y =>
    mapSpace.bijective_mapπ₀_map _ (fun b => sW.1 b.unop.len) (fun b => sP.1 b.unop.len)
      (isWeakEquivalence_lift_of_cover (fun b => sA.1 b.unop.len) (fun b => sB.1 b.unop.len)
        (fun b => sC.1 b.unop.len) h) x.point y.point
  have : L.Full := ⟨fun {x y} => (hL x y).2⟩
  have : L.Faithful := ⟨fun {x y} _ _ e => (hL x y).1 e⟩
  have : IsIso (L.map u) := by
    refine isIso_of_map_fst_snd sA sB sC sP (L.map u) (arrow_injective ?_) (arrow_injective ?_)
    · rw [arrow_map, arrow_map, HoArrow.map_map, hoPullbackFunctor.lift_comp_fst,
        ← arrow_map (hZ' := sA), h₁, arrow_id, arrow_id, point_map_obj, point_map_obj,
        point_map_obj]
      exact congrArg (fun k => HoArrow.id ((k.app (op ⦋0⦌)).app (op ⦋0⦌) p.point))
        (hoPullbackFunctor.lift_comp_fst (comp_eq_of_cover h)).symm
    · rw [arrow_map, arrow_map, HoArrow.map_map, hoPullbackFunctor.lift_comp_snd,
        ← arrow_map (hZ' := sB), h₂, arrow_id, arrow_id, point_map_obj, point_map_obj,
        point_map_obj]
      exact congrArg (fun k => HoArrow.id ((k.app (op ⦋0⦌)).app (op ⦋0⦌) p.point))
        (hoPullbackFunctor.lift_comp_snd (comp_eq_of_cover h)).symm
  exact isIso_of_fully_faithful L u

include sC h in
/-- A morphism of the corner is invertible when its two images are. -/
theorem isIso_of_cover {p q : HoPoint sW} (w : p ⟶ q)
    (h₁ : IsIso ((map (hZ' := sA) da).map w)) (h₂ : IsIso ((map (hZ' := sB) db).map w)) :
    IsIso w := by
  have hfg : map (hZ := sW) (hZ' := sA) da ⋙ map (hZ' := sC) f = map (hZ' := sB) db ⋙ map g := by
    rw [← map_comp, ← map_comp, comp_eq_of_cover h]
  -- the inverses of the two images come from the corner
  have e : arrow ((map (hZ' := sC) f).map (inv ((map (hZ' := sA) da).map w))) =
      arrow ((map (hZ' := sC) g).map (inv ((map (hZ' := sB) db).map w))) := by
    have := Functor.congr_hom hfg w
    simp only [Functor.map_inv, Functor.comp_map] at this ⊢
    simp only [this, IsIso.inv_comp, inv_eqToHom, Category.assoc]
    exact arrow_eqToHom_comp_comp_eqToHom _ _ _
  obtain ⟨u, hus, hut, hu₁, hu₂⟩ := HoArrow.exists_lift_of_cover (fun b => sW.1 b.unop.len)
    (fun b => sA.1 b.unop.len) (fun b => sB.1 b.unop.len) (fun b => sC.1 b.unop.len) h
    q.point p.point (arrow (inv ((map (hZ' := sA) da).map w)))
    (arrow (inv ((map (hZ' := sB) db).map w))) rfl rfl rfl rfl e
  obtain ⟨v, rfl⟩ := exists_arrow_eq u hus hut
  have v₁ : (map (hZ' := sA) da).map v = inv ((map (hZ' := sA) da).map w) := arrow_injective hu₁
  have v₂ : (map (hZ' := sB) db).map v = inv ((map (hZ' := sB) db).map w) := arrow_injective hu₂
  have := isIso_of_cover_of_eq_id sW sA sB sC h (w ≫ v) (by simp [v₁]) (by simp [v₂])
  have := isIso_of_cover_of_eq_id sW sA sB sC h (v ≫ w) (by simp [v₁]) (by simp [v₂])
  have hm : Mono w := mono_of_mono w v
  have : IsSplitEpi w := ⟨⟨{ section_ := inv (v ≫ w) ≫ v, id := by simp }⟩⟩
  exact isIso_of_mono_of_isSplitEpi w

end HoPoint

end HigherCat
