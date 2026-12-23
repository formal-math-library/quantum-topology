/-
A map to a hub moved along a path of its leg.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.CutLegs
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.EndsTransport
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.RelativePaths
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.FibrantHomotopy

/-!
# Maps to a hub at the points of a contractible leg

Let a map of a complete space to an injectively fibrant hub send an object to a point of a leg
whose levels are contractible. Then for every other point of the leg there is a map in its class
which sends the object there, and the two read the arrows at the object in the same way on the
legs.

## Main results

* `FusionFieldTheory.Handles.exists_legChange`: **moving along the leg.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace

noncomputable section

namespace FusionFieldTheory.Handles

variable {X H : NUpleSimplicialSpace.{0} 2} {F : (Fin 1 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
  (l : F ⟶ H.curry _⦋0⦌)

/-- A leg on paths. -/
def pathLeg : pathUple (n := 1) F ⟶ (pathUple H).curry _⦋0⦌ where
  app K := (ihom Δ[1]).map (l.app K)
  naturality _ _ f := by
    refine ((ihom Δ[1]).map_comp _ _).symm.trans ?_
    exact ((congrArg (ihom Δ[1]).map (l.naturality f)).trans ((ihom Δ[1]).map_comp _ _))

/-- The arrows on a leg of paths, read at an end. -/
def pathLegsEv (i : Fin 2) : legsHom (pathLeg l) (pathLeg l) ⟶ legsHom l l :=
  hoPullbackFunctor.map ((curryMap (pathUpleEv H i)).app (op ⦋1⦌))
    (pathUpleEv F i ⊗ₘ pathUpleEv F i)
    ((curryMap (pathUpleEv H i)).app (op ⦋0⦌) ⊗ₘ (curryMap (pathUpleEv H i)).app (op ⦋0⦌))
    (ends_comp_tensorHom _)
    (by
      rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
      have e : pathLeg l ≫ (curryMap (pathUpleEv H i)).app (op ⦋0⦌) = pathUpleEv F i ≫ l :=
        NatTrans.ext (funext fun K ↦ pathSpace.map_ev (l.app K) i)
      rw [e])

/-- The arrows on a leg as constant paths of them. -/
def pathLegsConst : legsHom l l ⟶ legsHom (pathLeg l) (pathLeg l) :=
  hoPullbackFunctor.map ((curryMap (pathUpleConst H)).app (op ⦋1⦌))
    (pathUpleConst F ⊗ₘ pathUpleConst F)
    ((curryMap (pathUpleConst H)).app (op ⦋0⦌) ⊗ₘ (curryMap (pathUpleConst H)).app (op ⦋0⦌))
    (ends_comp_tensorHom _)
    (by
      rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
      have e : l ≫ (curryMap (pathUpleConst H)).app (op ⦋0⦌) = pathUpleConst F ≫ pathLeg l :=
        pathUpleConst_naturality (n := 1) l
      rw [e])

/-- Constant paths followed by an end are the identity. -/
theorem pathLegsConst_ev (i : Fin 2) : pathLegsConst l ≫ pathLegsEv l i = 𝟙 _ := by
  refine (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).trans ?_
  refine (hoPullbackFunctor.map_congr (a' := 𝟙 _) (b' := 𝟙 _) (c' := 𝟙 _) _ _ ?_ ?_ ?_).trans
    (NatTrans.ext (funext fun K ↦ hoPullback.map_id _ _))
  · exact NatTrans.ext (funext fun K ↦ pathSpace.const_ev _ i)
  · rw [tensorHom_comp_tensorHom, pathUpleConst_ev, id_tensorHom_id]
  · rw [tensorHom_comp_tensorHom]
    have e : (curryMap (pathUpleConst H)).app (op ⦋0⦌) ≫
        (curryMap (pathUpleEv H i)).app (op ⦋0⦌) = 𝟙 _ :=
      NatTrans.ext (funext fun K ↦ pathSpace.const_ev _ i)
    rw [e, id_tensorHom_id]

variable {l}

/-- An object, pushed to the corner of the levels and back, is itself. -/
theorem objPoint_app_zero_comp (t : zeroIndex 2 ⟶ (consFunctor 1).obj (⦋0⦌, zeroIndex 1))
    (u : H.Obj) : (H.objPoint u).app (op (zeroIndex 1)) ≫ H.map t.op = SSet.const u := by
  refine (SSet.const_comp _ _).trans (congrArg SSet.const ?_)
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (H.map_comp _ _).symm _) _).trans ?_
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app ((congrArg H.map
    (Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _))).trans (H.map_id _)) _) _).trans rfl

/-- Maps from the point are compared at the index zero. -/
theorem pointMap_ext {n : ℕ} {Y : (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
    {a b : (Functor.const _).obj Δ[0] ⟶ Y}
    (h : a.app (op (zeroIndex n)) = b.app (op (zeroIndex n))) : a = b :=
  NatTrans.ext (funext fun K ↦ (Category.id_comp _).symm.trans ((a.naturality
    (toZero K.unop).op).trans ((congrArg (· ≫ _) h).trans ((b.naturality
      (toZero K.unop).op).symm.trans (Category.id_comp _)))))

/-- The map from the point with a given value at the index zero. -/
def pointMap {n : ℕ} {Y : (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
    (g : Δ[0] ⟶ Y.obj (op (zeroIndex n))) : (Functor.const _).obj Δ[0] ⟶ Y where
  app K := g ≫ Y.map (toZero K.unop).op
  naturality K K' f := (Category.id_comp _).trans (Eq.trans
    (congrArg (fun s ↦ g ≫ Y.map s) (show (toZero K'.unop).op = (toZero K.unop).op ≫ f from
      Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _)))
    ((congrArg (g ≫ ·) (Y.map_comp _ _)).trans (Category.assoc _ _ _).symm))

/-- Its value at the index zero. -/
theorem pointMap_app_zero {n : ℕ} {Y : (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
    (g : Δ[0] ⟶ Y.obj (op (zeroIndex n))) : (pointMap g).app (op (zeroIndex n)) = g := by
  refine (congrArg (fun s ↦ g ≫ Y.map s) (Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _) :
    (toZero (zeroIndex n)).op = 𝟙 _)).trans ?_
  rw [Y.map_id, Category.comp_id]


/-- A comparison on paths, read at an end. -/
theorem toLegsHom_pathLegsEv (Φ : X ⟶ pathUple H) {x : X.Obj}
    {c : (Functor.const _).obj Δ[0] ⟶ pathUple (n := 1) F}
    (hc : c ≫ pathLeg l = X.objPoint x ≫ (curryMap Φ).app (op ⦋0⦌)) (i : Fin 2)
    (hc' : (c ≫ pathUpleEv F i) ≫ l =
      X.objPoint x ≫ (curryMap (Φ ≫ pathUpleEv H i)).app (op ⦋0⦌)) :
    toLegsHom Φ hc hc ≫ pathLegsEv l i = toLegsHom (Φ ≫ pathUpleEv H i) hc' hc' := by
  refine (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).trans ?_
  exact hoPullbackFunctor.map_congr _ _ rfl (lift_map _ _ _ _) (tensorHom_comp_tensorHom _ _ _ _)

/-- Comparisons of equal maps. -/
theorem toLegsHom_congr {Φ Φ' : X ⟶ H} (hΦ : Φ = Φ') {x : X.Obj}
    {a a' : (Functor.const _).obj Δ[0] ⟶ F} (ha : a = a')
    (h : a ≫ l = X.objPoint x ≫ (curryMap Φ).app (op ⦋0⦌))
    (h' : a' ≫ l = X.objPoint x ≫ (curryMap Φ').app (op ⦋0⦌)) :
    toLegsHom Φ h h = toLegsHom Φ' h' h' := by
  subst hΦ ha
  rfl

/-- **Moving along the leg.** A map by a weak equivalence sending an object to a point of a
contractible leg has one sending it to a given point of the leg, which reads the arrows at the
object in the same way. -/
theorem exists_legChange (hX : IsCompleteNFoldSegal X) (hH : Canon.IsInjectivelyFibrant H)
    (Φ : X ⟶ H) (hΦ : ∀ K, IsWeakEquivalence (Φ.app K))
    (kF : ∀ K, SSet.KanComplex (F.obj K)) (cF : ∀ K, IsWeakEquivalence (toUnit (F.obj K)))
    {x : X.Obj} {c c' : (Functor.const _).obj Δ[0] ⟶ F}
    (hc : c ≫ l = X.objPoint x ≫ (curryMap Φ).app (op ⦋0⦌)) {u : H.Obj}
    (hu : c' ≫ l = H.objPoint u ≫ (curryMap (𝟙 H)).app (op ⦋0⦌)) :
    ∃ (Φ' : X ⟶ H) (_ : ∀ K, IsWeakEquivalence (Φ'.app K)) (_ : objMap Φ' x = u)
      (hc' : c' ≫ l = X.objPoint x ≫ (curryMap Φ').app (op ⦋0⦌)),
      Nonempty (hoCat.map (toLegsHom Φ' hc' hc') ≅ hoCat.map (toLegsHom Φ hc hc)) := by
  have kH : ∀ K, SSet.KanComplex (H.obj K) := fun K ↦ hH.kanComplex_obj K
  -- the path of the leg
  have := kF (op (zeroIndex 1))
  let z : (Fin 1 → SimplexCategory)ᵒᵖ := op (zeroIndex 1)
  obtain ⟨γ, hγ₀, hγ₁⟩ : ∃ γ : Δ[0] ⟶ pathSpace (F.obj z),
      γ ≫ pathSpace.ev _ 0 = c.app z ∧ γ ≫ pathSpace.ev _ 1 = c'.app z := by
    have : Subsingleton (SSet.π₀ (𝟙_ SSet.{0})) := ⟨fun a b ↦ by
      obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective a
      obtain ⟨b, rfl⟩ := SSet.π₀.mk_surjective b
      rw [(subsingleton_vertices_of_isTerminal isTerminalTensorUnit).elim a b]⟩
    have hπ : SSet.π₀.mk (X := F.obj z) (SSet.yonedaEquiv (c.app z)) =
        SSet.π₀.mk (SSet.yonedaEquiv (c'.app z)) :=
      (cF z).bijective_mapπ₀.1 (Subsingleton.elim _ _)
    obtain ⟨q, hq₀, hq₁⟩ := (pathSpace.exists_hom_iff_nonempty_edge _ _).2
      (nonempty_edge_of_π₀_mk_eq _ hπ)
    exact ⟨q, hq₀.trans (SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _)),
      hq₁.trans (SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _))⟩
  let d : (Functor.const _).obj Δ[0] ⟶ pathUple (n := 1) F :=
    pointMap (Y := pathUple (n := 1) F) γ
  have hd : ∀ (i : Fin 2) (b : (Functor.const _).obj Δ[0] ⟶ F),
      γ ≫ pathSpace.ev _ i = b.app z → d ≫ pathUpleEv F i = b := fun i b h ↦
    pointMap_ext ((congrArg (fun s : Δ[0] ⟶ pathSpace (F.obj z) ↦ s ≫ pathSpace.ev (F.obj z) i)
      (pointMap_app_zero (Y := pathUple (n := 1) F) γ)).trans h)
  -- the path of the object
  let t : zeroIndex 2 ⟶ (consFunctor 1).obj (⦋0⦌, zeroIndex 1) := fun i ↦
    SimplexCategory.const ⦋0⦌ _ 0
  let A : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0} := (Functor.const _).obj Δ[0]
  let j : A ⟶ X := pointMap (SSet.const x)
  have : Mono j := by
    have : ∀ K, Mono (j.app K) := fun K ↦ SSet.stdSimplex.isTerminalObj₀.mono_from _
    exact NatTrans.mono_of_mono_app _
  let q : A ⟶ pathUple H := pointMap (γ ≫ (ihom Δ[1]).map (l.app z ≫ H.map t.op))
  have hq₀ : j ≫ Φ = q ≫ pathUpleEv H 0 := pointMap_ext (by
    refine (congrArg (· ≫ _) (pointMap_app_zero _)).trans (Eq.trans ?_
      (congrArg (· ≫ _) (pointMap_app_zero _)).symm)
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg (γ ≫ ·) (pathSpace.map_ev _ 0))).symm
    refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hγ₀)).symm
    refine Eq.trans ?_ (Category.assoc (c.app z) (l.app z) (H.map t.op))
    refine (SSet.const_comp _ _).trans (Eq.trans ?_
      (congrArg (· ≫ H.map t.op) (NatTrans.congr_app hc z)).symm)
    rw [objPoint_comp_curryMap]
    exact (objPoint_app_zero_comp t _).symm)
  -- the homotopy
  have := Canon.mapSpace.fibration_precomp j hH
  have := Canon.mapSpace.kanComplex (X := X) hH
  obtain ⟨e, he⟩ := edgePaths_surjective q
  have he₀ : (Canon.mapSpace A H).δ 1 e = Canon.mapSpace.ofHom (j ≫ Φ) := by
    obtain ⟨w, hw⟩ := Canon.mapSpace.ofHom_surjective ((Canon.mapSpace A H).δ 1 e)
    rw [← hw, hq₀]
    refine congrArg Canon.mapSpace.ofHom ?_
    exact (edgePaths_eval e 0 1 (by decide) w hw.symm).symm.trans
      (congrArg (· ≫ Canon.pathDiagram.eval H 0) he)
  obtain ⟨y', hy, hy'⟩ := Canon.exists_lift_edge (Canon.mapSpace.precomp j H)
    (Canon.mapSpace.ofHom Φ) 1 e (he₀.trans (Canon.mapSpace.precomp_ofHom j Φ).symm)
  let Ψ : X ⟶ pathUple H := edgePaths y'
  have hj : j ≫ Ψ = q := by
    exact ((comp_edgePaths j y').trans (congrArg edgePaths hy')).trans he
  have hΨ₀ : Ψ ≫ pathUpleEv H 0 = Φ := edgePaths_eval y' 0 1 (by decide) Φ hy
  have hΨc : d ≫ pathLeg l = X.objPoint x ≫ (curryMap Ψ).app (op ⦋0⦌) := pointMap_ext (by
    let C := op ((consFunctor 1).obj (⦋0⦌, zeroIndex 1))
    refine (congrArg (fun s : Δ[0] ⟶ pathSpace (F.obj z) ↦ s ≫ (ihom Δ[1]).map (l.app z))
      (pointMap_app_zero (Y := pathUple (n := 1) F) γ)).trans ?_
    refine Eq.trans ?_ (congrArg (· ≫ Ψ.app C) (SSet.const_comp _ (X.map (toZero C.unop).op)))
    refine Eq.trans ?_ (NatTrans.congr_app hj C).symm
    change γ ≫ (ihom Δ[1]).map (l.app z) =
      (γ ≫ (ihom Δ[1]).map (l.app z ≫ H.map t.op)) ≫ (ihom Δ[1]).map (H.map (toZero C.unop).op)
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (γ ≫ ·) ((ihom Δ[1]).map_comp _ _))
    refine Eq.trans ?_ (congrArg (γ ≫ (ihom Δ[1]).map ·) ((Category.assoc _ _ _).trans
      (congrArg (l.app z ≫ ·) (H.map_comp _ _).symm))).symm
    refine congrArg (γ ≫ (ihom Δ[1]).map ·) ((Category.comp_id _).symm.trans
      (congrArg (l.app z ≫ ·) ?_))
    refine (H.map_id _).symm.trans (congrArg H.map (Quiver.Hom.unop_inj (funext fun i ↦ ?_)))
    fin_cases i <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦
      Subsingleton.elim (α := Fin 1) _ _)))
  -- the ends
  have hev : ∀ i b, γ ≫ pathSpace.ev _ i = b.app z →
      b ≫ l = X.objPoint x ≫ (curryMap (Ψ ≫ pathUpleEv H i)).app (op ⦋0⦌) := fun i b h ↦ by
    rw [← hd i b h, Category.assoc,
      show pathUpleEv F i ≫ l = pathLeg l ≫ (curryMap (pathUpleEv H i)).app (op ⦋0⦌) from
        NatTrans.ext (funext fun K ↦ (pathSpace.map_ev (l.app K) i).symm),
      ← Category.assoc, hΨc, Category.assoc]
    rfl
  have hc' := hev 1 c' hγ₁
  let Φ' := Ψ ≫ pathUpleEv H 1
  have hΨ : ∀ K, IsWeakEquivalence (Ψ.app K) := fun K ↦ by
    have := kH K
    exact IsWeakEquivalence.of_comp_right (isWeakEquivalence_pathSpace_ev _ 0)
      ((congrArg IsWeakEquivalence (NatTrans.congr_app hΨ₀ K)).mpr (hΦ K))
  have hx : objMap Φ' x = u := by
    have h := NatTrans.congr_app (hu.symm.trans hc') z
    rw [objPoint_comp_curryMap, objPoint_comp_curryMap] at h
    have h' := congrArg (· ≫ H.map t.op) h
    have h'' := ((objPoint_app_zero_comp t _).symm.trans h').trans (objPoint_app_zero_comp t _)
    have h₃ := congrArg SSet.yonedaEquiv h''
    rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h₃
    exact h₃.symm
  refine ⟨Φ', fun K ↦ ?_, hx, hc', ?_⟩
  · have := kH K
    exact (hΨ K).comp (isWeakEquivalence_pathSpace_ev _ 1)
  -- the two readings
  have hS : ∀ K, IsWeakEquivalence ((pathLegsConst l).app K) := fun K ↦ by
    have e := NatTrans.congr_app (pathLegsConst_ev l 0) K
    have hw := isWeakEquivalence_toLegsHom_app Ψ hΨc hΨc (fun J ↦ hX.2.1 J.unop)
      (fun J ↦ @kanComplex_pathSpace _ (kH J)) hΨ (fun J ↦ @kanComplex_pathSpace _ (kF J))
      (fun J ↦ IsWeakEquivalence.of_comp_left (isWeakEquivalence_pathSpace_const _)
        ((congrArg IsWeakEquivalence (toUnit_unique _ _)).mpr (cF J)))
      (fun J ↦ @kanComplex_pathSpace _ (kF J))
      (fun J ↦ IsWeakEquivalence.of_comp_left (isWeakEquivalence_pathSpace_const _)
        ((congrArg IsWeakEquivalence (toUnit_unique _ _)).mpr (cF J))) K
    have hev0 : IsWeakEquivalence ((pathLegsEv l 0).app K) := by
      refine IsWeakEquivalence.of_comp_left hw ?_
      rw [show (toLegsHom Ψ hΨc hΨc).app K ≫ (pathLegsEv l 0).app K =
        (toLegsHom _ (hev 0 c hγ₀) (hev 0 c hγ₀)).app K from NatTrans.congr_app
          ((toLegsHom_pathLegsEv Ψ hΨc 0 ((congrArg (· ≫ l) (hd 0 c hγ₀)).trans
            (hev 0 c hγ₀))).trans (toLegsHom_congr rfl (hd 0 c hγ₀) _ _)) K]
      exact isWeakEquivalence_toLegsHom_app _ _ _ (fun J ↦ hX.2.1 J.unop) kH
        (fun J ↦ (congrArg IsWeakEquivalence (NatTrans.congr_app hΨ₀ J)).mpr (hΦ J)) kF cF kF cF K
    exact IsWeakEquivalence.of_comp_right hev0
      ((congrArg IsWeakEquivalence e).mpr (isWeakEquivalence_of_isIso _))
  have hE := isEquivalence_hoCat_map_of_levelwise (pathLegsConst l)
    (kanComplex_legsHom_obj l l kH kF kF)
    (kanComplex_legsHom_obj _ _ (fun J ↦ @kanComplex_pathSpace _ (kH J))
      (fun J ↦ @kanComplex_pathSpace _ (kF J)) fun J ↦ @kanComplex_pathSpace _ (kF J)) hS
  have hE₀ := isEquivalence_hoCat_map_of_levelwise (toLegsHom Φ hc hc)
    (fun K ↦ kanComplex_homSpace_obj (fun J ↦ hX.2.1 J.unop) _ _ K)
    (kanComplex_legsHom_obj l l kH kF kF)
    (isWeakEquivalence_toLegsHom_app Φ hc hc (fun J ↦ hX.2.1 J.unop) kH hΦ kF cF kF cF)
  have := hE.2 (hE.1.1 (hE₀.1.1 (hX.1.homSpace _ _).isSegalSpace_zeroSlice))
  let S := hoCat.map (pathLegsConst l)
  have hS' : ∀ i, S ⋙ hoCat.map (pathLegsEv l i) = 𝟭 _ := fun i ↦ by
    rw [← hoCat.map_comp, pathLegsConst_ev, hoCat.map_id]
  have θ : hoCat.map (pathLegsEv l 1) ≅ hoCat.map (pathLegsEv l 0) :=
    (Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight S.asEquivalence.counitIso.symm _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft S.inv (eqToIso ((hS' 1).trans (hS' 0).symm)) ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight S.asEquivalence.counitIso _ ≪≫
    Functor.leftUnitor _
  have f₁ : toLegsHom Ψ hΨc hΨc ≫ pathLegsEv l 1 = toLegsHom Φ' hc' hc' :=
    (toLegsHom_pathLegsEv Ψ hΨc 1 ((congrArg (· ≫ l) (hd 1 c' hγ₁)).trans hc')).trans
      (toLegsHom_congr rfl (hd 1 c' hγ₁) _ _)
  have f₀ : toLegsHom Ψ hΨc hΨc ≫ pathLegsEv l 0 = toLegsHom Φ hc hc :=
    (toLegsHom_pathLegsEv Ψ hΨc 0 ((congrArg (· ≫ l) (hd 0 c hγ₀)).trans (hev 0 c hγ₀))).trans
      (toLegsHom_congr hΨ₀ (hd 0 c hγ₀) _ _)
  exact ⟨eqToIso (congrArg hoCat.map f₁.symm) ≪≫ eqToIso (hoCat.map_comp _ _) ≪≫
    Functor.isoWhiskerLeft _ θ ≪≫ eqToIso (hoCat.map_comp _ _).symm ≪≫
    eqToIso (congrArg hoCat.map f₀)⟩

end FusionFieldTheory.Handles
