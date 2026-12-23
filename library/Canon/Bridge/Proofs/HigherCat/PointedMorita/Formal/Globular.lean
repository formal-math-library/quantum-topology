import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.Paste
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.PinnedSides
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.Tensor
import Canon.Lemmas.HigherCat.ConstantSegal
import Canon.Lemmas.HigherCat.DiscreteBinaryProduct
import Canon.Lemmas.HigherCat.LoopDelooping
import Canon.Lemmas.HigherCat.UnderlyingSegalTerminal

/-!
# The interchange of globular cells

In a bisimplicial space with Segal rows and glued triangles, two vertical endomorphisms of a
degenerate edge commute when the first has a trivial right side and the second a trivial left
side: both lift to the spaces of edges with that vertex pinned, and an arrow between triangles
with the middle vertex pinned is determined by its two short sides.  It follows that such an
endomorphism is invertible as soon as it has a right inverse and its two sides are invertible,
without any horizontal inverse.

## Main results

* `HigherCat.HoPoint.comp_comm_of_pinned`
* `HigherCat.HoPoint.isIso_of_globular`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits

namespace HigherCat

/-- The map from the point into a simplicial space given by the degeneracies of a vertex. -/
def pointMap (Z : SimplicialObject SSet.{u}) (x : (Z _⦋0⦌) _⦋0⦌) :
    (Functor.const SimplexCategoryᵒᵖ).obj (Δ[0] : SSet.{u}) ⟶ Z where
  app k := SSet.const x ≫ Z.map (SimplexCategory.const k.unop ⦋0⦌ 0).op
  naturality k l φ := by
    have e : φ.unop ≫ SimplexCategory.const k.unop ⦋0⦌ 0 = SimplexCategory.const l.unop ⦋0⦌ 0 :=
      SimplexCategory.isTerminalZero.hom_ext _ _
    rw [Category.assoc, ← Functor.map_comp, ← Quiver.Hom.op_unop φ, ← op_comp, e]
    exact Category.id_comp _

/-- The value of the map from the point at level `0` is the vertex. -/
theorem pointMap_app_zero (Z : SimplicialObject SSet.{u}) (x : (Z _⦋0⦌) _⦋0⦌)
    (p : (Δ[0] : SSet.{u}) _⦋0⦌) : ((pointMap Z x).app (op ⦋0⦌)).app (op ⦋0⦌) p = x := by
  change ((SSet.const x ≫ Z.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op).app (op ⦋0⦌)) p = x
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _, op_id, Z.map_id,
    Category.comp_id]
  simp

/-- Between two points of the constant simplicial space on the point there is one class of
arrows. -/
theorem subsingleton_π₀_mapSpace_point
    (x y : (((Functor.const SimplexCategoryᵒᵖ).obj (Δ[0] : SSet.{u})) _⦋0⦌) _⦋0⦌) :
    Subsingleton (SSet.π₀ (mapSpace ((Functor.const SimplexCategoryᵒᵖ).obj (Δ[0] : SSet.{u}))
      x y)) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective a
  obtain ⟨b, rfl⟩ := SSet.π₀.mk_surjective b
  have hT : IsTerminal ((Δ[0] : SSet.{u}) ⊗ Δ[0]) := IsTerminal.ofUniqueHom
    (fun _ => lift (SSet.stdSimplex.isTerminalObj₀.from _) (SSet.stdSimplex.isTerminalObj₀.from _))
    fun _ m => CartesianMonoidalCategory.hom_ext _ _
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  refine congrArg SSet.π₀.mk (SSet.yonedaEquiv.symm.injective (hoPullback.hom_ext ?_ ?_ ?_))
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  · exact (pathSpace.isTerminal hT).hom_ext _ _

/-- The image of a pair of points with the constant path is the pair of their images. -/
theorem hoPullbackFunctor.map_pairPoint {A B C A' B' C' : SimplicialObject SSet.{u}} {f : A ⟶ C}
    {g : B ⟶ C} {f' : A' ⟶ C'} {g' : B' ⟶ C'} (a : A ⟶ A') (b : B ⟶ B') (c : C ⟶ C')
    (h₁ : f ≫ c = a ≫ f') (h₂ : g ≫ c = b ≫ g') {x : (A _⦋0⦌) _⦋0⦌} {y : (B _⦋0⦌) _⦋0⦌}
    {x' : (A' _⦋0⦌) _⦋0⦌} {y' : (B' _⦋0⦌) _⦋0⦌}
    (h : (f.app (op ⦋0⦌)).app (op ⦋0⦌) x = (g.app (op ⦋0⦌)).app (op ⦋0⦌) y)
    (hx : (a.app (op ⦋0⦌)).app (op ⦋0⦌) x = x') (hy : (b.app (op ⦋0⦌)).app (op ⦋0⦌) y = y')
    (h' : (f'.app (op ⦋0⦌)).app (op ⦋0⦌) x' = (g'.app (op ⦋0⦌)).app (op ⦋0⦌) y') :
    ((hoPullbackFunctor.map a b c h₁ h₂).app (op ⦋0⦌)).app (op ⦋0⦌)
        (hoPullbackFunctor.pairPoint f g h) = hoPullbackFunctor.pairPoint f' g' h' := by
  subst hx hy
  have hf : f.app (op ⦋0⦌) ≫ c.app (op ⦋0⦌) = a.app (op ⦋0⦌) ≫ f'.app (op ⦋0⦌) :=
    congrArg (fun t : A ⟶ C' => t.app (op ⦋0⦌)) h₁
  have hg : g.app (op ⦋0⦌) ≫ c.app (op ⦋0⦌) = b.app (op ⦋0⦌) ≫ g'.app (op ⦋0⦌) :=
    congrArg (fun t : B ⟶ C' => t.app (op ⦋0⦌)) h₂
  change (hoPullback.map (a.app (op ⦋0⦌)) (b.app (op ⦋0⦌)) (c.app (op ⦋0⦌)) hf hg).app (op ⦋0⦌)
    (hoPullbackFunctor.pairPoint f g h) = _
  unfold hoPullbackFunctor.pairPoint
  refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
  rw [hoPullback.lift_map]
  exact (hoPullback.lift_congr _ (SSet.const_comp _ _) (SSet.const_comp _ _))

section Pinned

variable {W W' W'' Z : SimplicialObject SSet.{u}} (x : (Z _⦋0⦌) _⦋0⦌)

/-- A simplicial space over `Z` pinned at a vertex `x`. -/
noncomputable abbrev pinned (φ : W ⟶ Z) : SimplicialObject SSet.{u} :=
  hoPullbackFunctor φ (pointMap Z x)

/-- A pinned Segal space is a Segal space. -/
theorem isSegalSpace_pinned {φ : W ⟶ Z} (sW : IsSegalSpace W) (sZ : IsSegalSpace Z) :
    IsSegalSpace (pinned x φ) :=
  haveI : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  isSegalSpace_hoPullbackFunctor _ _ sW sZ (isSegalSpace_const _)

/-- The map of pinned spaces of a map over `Z`. -/
noncomputable def pinnedMap {φ : W ⟶ Z} {φ' : W' ⟶ Z} (a : W ⟶ W') (h : φ = a ≫ φ') :
    pinned x φ ⟶ pinned x φ' :=
  hoPullbackFunctor.map a (𝟙 _) (𝟙 _) (by rw [Category.comp_id, h])
    (by rw [Category.comp_id, Category.id_comp])

/-- Maps of pinned spaces compose. -/
theorem pinnedMap_comp {φ : W ⟶ Z} {φ' : W' ⟶ Z} {φ'' : W'' ⟶ Z} (a : W ⟶ W') (b : W' ⟶ W'')
    (h : φ = a ≫ φ') (h' : φ' = b ≫ φ'') {c : W ⟶ W''} (hc : a ≫ b = c) (h'' : φ = c ≫ φ'') :
    pinnedMap x a h ≫ pinnedMap x b h' = pinnedMap x c h'' := by
  subst hc
  exact (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).trans
    (hoPullbackFunctor.map_congr _ _ rfl (Category.id_comp _) (Category.id_comp _))

/-- A map of pinned spaces followed by the projection. -/
theorem pinnedMap_comp_fst {φ : W ⟶ Z} {φ' : W' ⟶ Z} (a : W ⟶ W') (h : φ = a ≫ φ') :
    pinnedMap x a h ≫ hoPullbackFunctor.fst φ' (pointMap Z x) =
      hoPullbackFunctor.fst φ (pointMap Z x) ≫ a :=
  hoPullbackFunctor.map_fst _ _ _ _ _

namespace HoPoint

/-- An endomorphism with trivial image in `Z` lifts to the space pinned at `x`. -/
theorem exists_pinned_lift {sW : IsSegalSpace W} (sZ : IsSegalSpace Z) {φ : W ⟶ Z}
    (sP : IsSegalSpace (pinned x φ)) {e : HoPoint sW} (u : e ⟶ e)
    (hu : (arrow u).map φ = HoArrow.id x) :
    ∃ (hs : (φ.app (op ⦋0⦌)).app (op ⦋0⦌) e.point = ((pointMap Z x).app (op ⦋0⦌)).app (op ⦋0⦌)
        (SSet.stdSimplex.obj₀Equiv.symm 0))
      (v : (⟨hoPullbackFunctor.pairPoint φ (pointMap Z x) hs⟩ : HoPoint sP) ⟶
        ⟨hoPullbackFunctor.pairPoint φ (pointMap Z x) hs⟩),
      (arrow v).map (hoPullbackFunctor.fst φ (pointMap Z x)) = arrow u := by
  have := sZ.1 0
  have := sZ.1 1
  obtain ⟨hs, _, v, hvs, hvt, hv₁, -⟩ := HoArrow.exists_arrow_over φ (pointMap Z x) (arrow u)
    (HoArrow.id (SSet.stdSimplex.obj₀Equiv.symm 0))
    (by rw [hu, HoArrow.map_id_arrow, pointMap_app_zero])
  obtain ⟨v', rfl⟩ := exists_arrow_eq (hZ := sP) v
    (p := ⟨hoPullbackFunctor.pairPoint _ _ hs⟩) (q := ⟨hoPullbackFunctor.pairPoint _ _ hs⟩)
    hvs hvt
  exact ⟨hs, v', hv₁⟩

/-- A map of pinned spaces that factors through `Z` kills the endomorphisms. -/
theorem map_pinnedMap_eq_id (sZ : IsSegalSpace Z) {φ : W ⟶ Z} {φ' : W' ⟶ Z}
    {sP : IsSegalSpace (pinned x φ)} {sP' : IsSegalSpace (pinned x φ')} (b : Z ⟶ W')
    (hb : b ≫ φ' = 𝟙 Z) {a : W ⟶ W'} (ha : a = φ ≫ b) (h : φ = a ≫ φ') {p : HoPoint sP}
    (v : p ⟶ p) : (map (hZ' := sP') (pinnedMap x a h)).map v = 𝟙 _ := by
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  have sN : IsSegalSpace (pinned x (𝟙 Z)) := isSegalSpace_pinned x sZ sZ
  let ψ := pinnedMap x (φ' := 𝟙 Z) φ (Category.comp_id φ).symm
  have hv : (map (hZ' := sN) ψ).map v = 𝟙 _ :=
    (mapSpace.bijective_mapπ₀_map (hoPullbackFunctor.snd (𝟙 Z) (pointMap Z x))
      (fun k => sN.1 k.unop.len) (fun _ => ‹SSet.KanComplex (Δ[0] : SSet.{u})›)
      (fun k => by
        have := sZ.1 k.unop.len
        exact @isWeakEquivalence_hoPullback_snd_id Δ[0] (Z.obj k) ((pointMap Z x).app k)
          kanComplex_stdSimplex_zero (sZ.1 k.unop.len)) _ _).1
      ((subsingleton_π₀_mapSpace_point _ _).elim _ _)
  apply arrow_injective
  rw [arrow_map, ← pinnedMap_comp x φ b (Category.comp_id φ).symm hb.symm ha.symm h,
    ← HoArrow.map_map, ← arrow_map (hZ' := sN), hv, arrow_id, HoArrow.map_id_arrow, arrow_id]
  refine congrArg HoArrow.id ?_
  rfl

variable {Y : SimplicialObject (SimplicialObject SSet.{u})} (hS : ∀ a : ℕ, IsSegalSpace (Y _⦋a⦌))

include hS in
/-- An arrow between triangles with the middle vertex pinned is determined by its two short
sides. -/
theorem eq_of_pinned_faces (hG : HasGluedTriangles Y) (x : (Y _⦋0⦌ _⦋0⦌) _⦋0⦌)
    {sM : IsSegalSpace (pinned x (Y.δ (2 : Fin 3) ≫ Y.δ (0 : Fin 2)))}
    (sR : IsSegalSpace (pinned x (Y.δ (0 : Fin 2))))
    (sL : IsSegalSpace (pinned x (Y.δ (1 : Fin 2)))) {p q : HoPoint sM} (v w : p ⟶ q)
    (hR : (map (hZ' := sR) (pinnedMap x (φ' := Y.δ (0 : Fin 2)) (Y.δ (2 : Fin 3)) rfl)).map v =
      (map (pinnedMap x (φ' := Y.δ (0 : Fin 2)) (Y.δ (2 : Fin 3)) rfl)).map w)
    (hL : (map (hZ' := sL) (pinnedMap x (φ' := Y.δ (1 : Fin 2)) (Y.δ (0 : Fin 3))
        (comp_eq_of_cover hG))).map v =
      (map (pinnedMap x (φ' := Y.δ (1 : Fin 2)) (Y.δ (0 : Fin 3)) (comp_eq_of_cover hG))).map w) :
    v = w := by
  let W : Bool → SimplicialObject SSet.{u} := fun i =>
    cond i (pinned x (Y.δ (1 : Fin 2))) (pinned x (Y.δ (0 : Fin 2)))
  have sW : ∀ i, IsSegalSpace (W i) := fun i => by cases i <;> assumption
  let P : ∀ i, pinned x (Y.δ (2 : Fin 3) ≫ Y.δ (0 : Fin 2)) ⟶ W i := fun i => match i with
    | false => pinnedMap x (Y.δ (2 : Fin 3)) rfl
    | true => pinnedMap x (Y.δ (0 : Fin 3)) (comp_eq_of_cover hG)
  have hP : ∀ k, IsWeakEquivalence (Pi.lift fun i => (P i).app k) := fun k => by
    refine (isWeakEquivalence_lift_iff_pi_lift_bool (fun i => (W i).obj k)
      (fun i => (P i).app k)).1 ?_
    have := (hS 0).1 k.unop.len
    have := (hS 1).1 k.unop.len
    have := (hS 2).1 k.unop.len
    exact @isWeakEquivalence_lift_hoPullback_map_middle ((Y _⦋2⦌).obj k) ((Y _⦋1⦌).obj k)
      ((Y _⦋1⦌).obj k) ((Y _⦋0⦌).obj k) ((hS 2).1 k.unop.len) ((hS 1).1 k.unop.len)
      ((hS 1).1 k.unop.len) ((hS 0).1 k.unop.len) _ _ _ _ (hG k).w
      (hG k).isWeakEquivalence_lift ((pointMap (Y _⦋0⦌) x).app k)
  have := isEquivalence_pi' sM sW P hP
  refine (piFunctor sM sW P).map_injective (funext fun i => ?_)
  cases i
  · exact hR
  · exact hL

include hS in
/-- Endomorphisms of a degenerate edge, the first with a trivial right side and the second with a
trivial left side, commute. -/
theorem comp_comm_of_pinned (hG : HasGluedTriangles Y) (x : HoPoint (hS 0))
    (u f : (map (hZ' := hS 1) (Y.σ (0 : Fin 1))).obj x ⟶ (map (Y.σ (0 : Fin 1))).obj x)
    (hu : (arrow u).map (Y.δ (0 : Fin 2)) = HoArrow.id x.point)
    (hf : (arrow f).map (Y.δ (1 : Fin 2)) = HoArrow.id x.point) : u ≫ f = f ≫ u := by
  have s₁ : Y.σ (1 : Fin 2) ≫ Y.δ (2 : Fin 3) = 𝟙 _ := Y.δ_comp_σ_succ' rfl
  have s₀ : Y.σ (0 : Fin 2) ≫ Y.δ (0 : Fin 3) = 𝟙 _ := Y.δ_comp_σ_self' rfl
  have t₀ : Y.σ (0 : Fin 1) ≫ Y.δ (0 : Fin 2) = 𝟙 _ := Y.δ_comp_σ_self' rfl
  have t₁ : Y.σ (0 : Fin 1) ≫ Y.δ (1 : Fin 2) = 𝟙 _ := Y.δ_comp_σ_succ' rfl
  have hR : Y.δ (0 : Fin 2) = Y.σ (1 : Fin 2) ≫ Y.δ (2 : Fin 3) ≫ Y.δ (0 : Fin 2) :=
    (by rw [reassoc_of% s₁])
  have hL : Y.δ (1 : Fin 2) = Y.σ (0 : Fin 2) ≫ Y.δ (2 : Fin 3) ≫ Y.δ (0 : Fin 2) :=
    (by rw [comp_eq_of_cover hG, reassoc_of% s₀])
  have sM : IsSegalSpace (pinned x.point (Y.δ (2 : Fin 3) ≫ Y.δ (0 : Fin 2))) :=
    isSegalSpace_pinned _ (hS 2) (hS 0)
  have sR : IsSegalSpace (pinned x.point (Y.δ (0 : Fin 2))) := isSegalSpace_pinned _ (hS 1) (hS 0)
  have sL : IsSegalSpace (pinned x.point (Y.δ (1 : Fin 2))) := isSegalSpace_pinned _ (hS 1) (hS 0)
  obtain ⟨hs, u', hu₁⟩ := exists_pinned_lift x.point (hS 0) sR u hu
  obtain ⟨hs', f', hf₁⟩ := exists_pinned_lift x.point (hS 0) sL f hf
  -- both lift to endomorphisms of the doubly degenerate triangle
  let FR := map (hZ := sR) (hZ' := sM) (pinnedMap x.point (Y.σ (1 : Fin 2)) hR)
  let FL := map (hZ := sL) (hZ' := sM) (pinnedMap x.point (Y.σ (0 : Fin 2)) hL)
  have hz : FL.obj ⟨hoPullbackFunctor.pairPoint _ _ hs'⟩ =
      FR.obj ⟨hoPullbackFunctor.pairPoint _ _ hs⟩ := by
    refine congrArg HoPoint.mk ?_
    have e : Y.σ (0 : Fin 1) ≫ Y.σ (0 : Fin 2) = Y.σ (0 : Fin 1) ≫ Y.σ (1 : Fin 2) :=
      Y.σ_comp_σ (i := 0) (j := 0) le_rfl
    have e' : Y.σ (0 : Fin 1) ≫ Y.σ (0 : Fin 2) ≫ Y.δ (2 : Fin 3) ≫ Y.δ (0 : Fin 2) = 𝟙 _ := by
      rw [← hL, t₁]
    have h := (congrArg (fun k => (k.app (op ⦋0⦌)).app (op ⦋0⦌) x.point) e').trans
      (pointMap_app_zero (Y _⦋0⦌) x.point (SSet.stdSimplex.obj₀Equiv.symm 0)).symm
    exact (hoPullbackFunctor.map_pairPoint _ _ _ _ _ hs' rfl rfl h).trans
      (hoPullbackFunctor.map_pairPoint _ _ _ _ _ hs
        (congrArg (fun k => (k.app (op ⦋0⦌)).app (op ⦋0⦌) x.point) e.symm) rfl h).symm
  let a := FR.map u'
  let b := eqToHom hz.symm ≫ FL.map f' ≫ eqToHom hz
  have hab : a ≫ b = b ≫ a := by
    refine eq_of_pinned_faces hS hG x.point sR sL _ _ ?_ ?_
    · have hb : (map (hZ' := sR) (pinnedMap x.point (φ' := Y.δ (0 : Fin 2))
          (Y.δ (2 : Fin 3)) rfl)).map (FL.map f') = 𝟙 _ := by
        refine arrow_injective ?_
        rw [arrow_map, arrow_map, HoArrow.map_map, pinnedMap_comp x.point _ _ _ _ rfl
          (by rw [Category.assoc]; exact hL), ← arrow_map (hZ' := sR)]
        refine (congrArg arrow (map_pinnedMap_eq_id x.point (hS 0) (Y.σ (0 : Fin 1)) t₀
          (a := Y.σ (0 : Fin 2) ≫ Y.δ (2 : Fin 3))
          (Y.δ_comp_σ_of_gt (i := 1) (j := 0) (by decide)) _ f')).trans ?_
        rw [arrow_id, arrow_id]
        exact congrArg HoArrow.id (congrArg (fun k : pinned x.point (Y.δ (1 : Fin 2)) ⟶
            pinned x.point (Y.δ (0 : Fin 2)) => (k.app (op ⦋0⦌)).app (op ⦋0⦌)
              (hoPullbackFunctor.pairPoint _ _ hs'))
          (pinnedMap_comp x.point _ _ hL rfl rfl (by rw [Category.assoc]; exact hL))).symm
      simp [b, hb, eqToHom_map]
    · have ha : (map (hZ' := sL) (pinnedMap x.point (φ' := Y.δ (1 : Fin 2))
          (Y.δ (0 : Fin 3)) (comp_eq_of_cover hG))).map a = 𝟙 _ := by
        have h' : Y.δ (0 : Fin 2) = (Y.σ (1 : Fin 2) ≫ Y.δ (0 : Fin 3)) ≫ Y.δ (1 : Fin 2) := by
          rw [Category.assoc, ← comp_eq_of_cover hG]; exact hR
        refine arrow_injective ?_
        rw [arrow_map, arrow_map, HoArrow.map_map,
          pinnedMap_comp x.point _ _ _ _ rfl h', ← arrow_map (hZ' := sL)]
        refine (congrArg arrow (map_pinnedMap_eq_id x.point (hS 0) (Y.σ (0 : Fin 1)) t₁
          (a := Y.σ (1 : Fin 2) ≫ Y.δ (0 : Fin 3))
          (Y.δ_comp_σ_of_le (i := 0) (j := 0) le_rfl) h' u')).trans ?_
        rw [arrow_id, arrow_id]
        exact congrArg HoArrow.id (congrArg (fun k : pinned x.point (Y.δ (0 : Fin 2)) ⟶
            pinned x.point (Y.δ (1 : Fin 2)) => (k.app (op ⦋0⦌)).app (op ⦋0⦌)
              (hoPullbackFunctor.pairPoint _ _ hs))
          (pinnedMap_comp x.point _ _ hR (comp_eq_of_cover hG) rfl h')).symm
      simp [ha]
  -- their long sides are the two endomorphisms
  let d := map (hZ := sM) (hZ' := hS 1) (hoPullbackFunctor.fst _ _ ≫ Y.δ (1 : Fin 3))
  have da : arrow (d.map a) = arrow u := by
    rw [arrow_map, arrow_map, HoArrow.map_map, ← Category.assoc, pinnedMap_comp_fst,
      Category.assoc, show Y.σ (1 : Fin 2) ≫ Y.δ (1 : Fin 3) = 𝟙 _ from Y.δ_comp_σ_self' rfl,
      Category.comp_id, hu₁]
  have db : arrow (d.map b) = arrow f := by
    rw [arrow_map, arrow_eqToHom_comp_comp_eqToHom, arrow_map, HoArrow.map_map, ← Category.assoc,
      pinnedMap_comp_fst, Category.assoc,
      show Y.σ (0 : Fin 2) ≫ Y.δ (1 : Fin 3) = 𝟙 _ from Y.δ_comp_σ_succ' rfl,
      Category.comp_id, hf₁]
  have c₁ := isComposite_arrow (d.map a) (d.map b)
  have c₂ := isComposite_arrow (d.map b) (d.map a)
  rw [← d.map_comp, da, db] at c₁ c₂
  rw [← hab] at c₂
  obtain ⟨w, hw⟩ := exists_arrow_eq (hZ := hS 1) (arrow (d.map (a ≫ b)))
    (p := (map (Y.σ (0 : Fin 1))).obj x) (q := (map (Y.σ (0 : Fin 1))).obj x)
    (congrArg HoArrow.src da) (congrArg HoArrow.tgt da)
  rw [← hw, isComposite_arrow_iff] at c₁ c₂
  rw [c₁, c₂]

include hS in
/-- An endomorphism of a degenerate edge with a trivial left side and an invertible right side is
invertible if it is the first factor of an invertible composite with such a second factor. -/
theorem isIso_of_globular (hG : HasGluedTriangles Y) (x : HoPoint (hS 0))
    (f g : (map (hZ' := hS 1) (Y.σ (0 : Fin 1))).obj x ⟶ (map (Y.σ (0 : Fin 1))).obj x)
    (hf : (arrow f).map (Y.δ (1 : Fin 2)) = HoArrow.id x.point)
    (hf₁ : IsIso ((map (hZ' := hS 0) (Y.δ (0 : Fin 2))).map f)) [IsIso (f ≫ g)] : IsIso f := by
  let R := map (hZ := hS 1) (hZ' := hS 0) (Y.δ (0 : Fin 2))
  have hpt : ∀ i : Fin 2, ((map (hZ := hS 1) (hZ' := hS 0) (Y.δ i)).obj
      ((map (Y.σ (0 : Fin 1))).obj x)).point = x.point := fun i => by
    have e : Y.σ (0 : Fin 1) ≫ Y.δ i = 𝟙 _ := by
      fin_cases i
      · exact Y.δ_comp_σ_self' rfl
      · exact Y.δ_comp_σ_succ' rfl
    exact congrArg (fun k => (k.app (op ⦋0⦌)).app (op ⦋0⦌) x.point) e
  have one : ∀ (i : Fin 2) {v : (map (hZ' := hS 1) (Y.σ (0 : Fin 1))).obj x ⟶
      (map (Y.σ (0 : Fin 1))).obj x},
      (arrow v).map (Y.δ i) = HoArrow.id x.point ↔ (map (hZ' := hS 0) (Y.δ i)).map v = 𝟙 _ := by
    intro i v
    rw [← arrow_map (hZ' := hS 0), ← arrow_injective.eq_iff (b := (𝟙 _)), arrow_id, hpt]
  let h := g ≫ inv (f ≫ g)
  have fh : f ≫ h = 𝟙 _ := (Category.assoc _ _ _).symm.trans (IsIso.hom_inv_id _)
  have : IsIso (R.map f) := hf₁
  have e : R.map h = inv (R.map f) :=
    IsIso.eq_inv_of_hom_inv_id (by rw [← R.map_comp, fh, R.map_id])
  have hu : (arrow (h ≫ f)).map (Y.δ (0 : Fin 2)) = HoArrow.id x.point :=
    (one 0).2 (by rw [Functor.map_comp]; change R.map h ≫ R.map f = _; rw [e, IsIso.inv_hom_id])
  have hc := comp_comm_of_pinned hS hG x (h ≫ f) f hu hf
  rw [reassoc_of% fh, Category.assoc] at hc
  have hh : h ≫ f = 𝟙 _ := by
    have := congrArg (· ≫ h) hc
    simpa [fh] using this
  exact ⟨h, fh, hh⟩

end HoPoint

end Pinned

end HigherCat
