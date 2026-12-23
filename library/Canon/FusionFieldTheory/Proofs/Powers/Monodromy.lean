/-
The monodromy of families over the circle.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.EdgePaths
import Canon.FusionFieldTheory.Proofs.Powers.Circle
import Canon.Lemmas.FusionFieldTheory.Powers.EqualizerComponents
import Canon.Lemmas.HigherCat.SegalSpaceInvariance

/-!
# Monodromy of families over the circle

In a Segal space `W` an object of the families over the circle is a loop of objects, so it gives
an automorphism of its value at the base point: its monodromy. A morphism of families commutes
with the two monodromies at the base point, and every such morphism at the base point comes from
one of families. So two families with trivial monodromy have as many different morphisms as
their values, and two families with different morphisms have one at the base point which the
loops fix.

## Main results

* `FusionFieldTheory.pathSpaceArrow_circleRestrict`: the arrow of the loop of a family.
* `FusionFieldTheory.monodromy_comm`: morphisms of families commute with the monodromies.
* `FusionFieldTheory.exists_map_eq_of_monodromy_comm`: morphisms which commute come from families.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
open HigherCat HomotopicalAlgebra SSet.modelCategoryQuillen
open CobordismLow.DimensionOne (evalPower)

noncomputable section

namespace FusionFieldTheory

variable {W : SimplicialObject SSet.{0}}

/-- The two functors of the ends on families over the interval. -/
abbrev intervalEnd (hW : IsSegalSpace W) (hI : IsSegalSpace (W ⋙ ihom (Δ[1] : SSet.{0})))
    (i : Fin 2) : HoPoint hI ⥤ HoPoint hW :=
  HoPoint.map (evalPower W (SSet.stdSimplex.obj₀Equiv.symm i))

/-- The families over the interval in a Segal space form one. -/
theorem isSegalSpace_interval (hW : IsSegalSpace W) :
    IsSegalSpace (W ⋙ ihom (Δ[1] : SSet.{0})) :=
  (isSegalSpace_iff_of_isWeakEquivalence
    (evalPower W (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)))
    (fun m ↦ have := hW.1 m; isWeakEquivalence_pathSpace_ev (W _⦋m⦌) 0)
    (fun m ↦ have := hW.1 m; kanComplex_pathSpace (W _⦋m⦌)) hW.1).2 hW

/-- The start of families over the interval is bijective on morphisms. -/
theorem bijective_intervalEnd_map {hW : IsSegalSpace W}
    {hI : IsSegalSpace (W ⋙ ihom (Δ[1] : SSet.{0}))} (P Q : HoPoint hI) :
    Function.Bijective ((intervalEnd hW hI 0).map : (P ⟶ Q) → _) :=
  mapSpace.bijective_mapπ₀_map _ (fun m ↦ hI.1 m.unop.len) (fun m ↦ hW.1 m.unop.len)
    (fun m ↦ have := hW.1 m.unop.len; isWeakEquivalence_pathSpace_ev (W.obj m) 0) P.point Q.point

/-- **The arrows of paths are natural** along morphisms of families over the interval. -/
theorem intervalEnd_comm {hW : IsSegalSpace W}
    {hI : IsSegalSpace (W ⋙ ihom (Δ[1] : SSet.{0}))} [SSet.KanComplex (W _⦋0⦌)]
    {P Q : HoPoint hI} (w : P ⟶ Q)
    (a : (intervalEnd hW hI 0).obj P ⟶ (intervalEnd hW hI 1).obj P)
    (ha : HoPoint.arrow a = (pathSpaceArrow (L := W _⦋0⦌) P.point).map (constMap W))
    (b : (intervalEnd hW hI 0).obj Q ⟶ (intervalEnd hW hI 1).obj Q)
    (hb : HoPoint.arrow b = (pathSpaceArrow (L := W _⦋0⦌) Q.point).map (constMap W)) :
    a ≫ (intervalEnd hW hI 1).map w = (intervalEnd hW hI 0).map w ≫ b := by
  let c : W ⟶ W ⋙ ihom (Δ[1] : SSet.{0}) :=
    CobordismLow.DimensionOne.constPower W (Δ[1] : SSet.{0})
  let σ := HoPoint.map (hZ := hW) (hZ' := hI) c
  have hc : ∀ i, c ≫ evalPower W (SSet.stdSimplex.obj₀Equiv.symm i) = 𝟙 W := fun i ↦
    NatTrans.ext (funext fun m ↦ Canon.constantFamilyMaps_evalVertex _ _)
  have hσ : ∀ i, σ ⋙ intervalEnd hW hI i = 𝟭 (HoPoint hW) := fun i ↦ by
    rw [← HoPoint.map_comp, hc, HoPoint.map_id]
  have hev : ∀ i, constMap (W ⋙ ihom (Δ[1] : SSet.{0})) ≫
      evalPower W (SSet.stdSimplex.obj₀Equiv.symm i) =
      constSpaceMap (pathSpace.ev (W _⦋0⦌) i) ≫ constMap W := fun i ↦
    (constMap_naturality _).symm
  have lift : ∀ R : HoPoint hI, ∃ u : σ.obj ((intervalEnd hW hI 0).obj R) ⟶ R,
      (intervalEnd hW hI 0).map u = eqToHom (Functor.congr_obj (hσ 0) _) ∧
      ∀ d : (intervalEnd hW hI 0).obj R ⟶ (intervalEnd hW hI 1).obj R,
        HoPoint.arrow d = (pathSpaceArrow (L := W _⦋0⦌) R.point).map (constMap W) →
          (intervalEnd hW hI 1).map u = eqToHom (Functor.congr_obj (hσ 1) _) ≫ d := by
    intro R
    let u₀ := (existsUnique_arrow_from_const (L := W _⦋0⦌) R.point).exists.choose
    obtain ⟨hs, ht, hm⟩ :=
      (existsUnique_arrow_from_const (L := W _⦋0⦌) R.point).exists.choose_spec
    obtain ⟨u, hu⟩ := HoPoint.exists_arrow_eq (hZ := hI)
      (u₀.map (constMap (W ⋙ ihom (Δ[1] : SSet.{0}))))
      (p := σ.obj ((intervalEnd hW hI 0).obj R)) (q := R)
      ((constMap_app_zero_apply _ _).trans hs) ((constMap_app_zero_apply _ _).trans ht)
    refine ⟨u, HoPoint.arrow_injective ?_, fun d hd ↦ HoPoint.arrow_injective ?_⟩
    · rw [HoPoint.arrow_map, hu, HoArrow.map_map, hev, ← HoArrow.map_map, hm,
        HoPoint.arrow_eqToHom, HoArrow.map_id_arrow, constMap_app_zero_apply]
      exact congrArg HoArrow.id (congrArg HoPoint.point
        (Functor.congr_obj (hσ 0) ((intervalEnd hW hI 0).obj R))).symm
    · rw [HoPoint.arrow_map, hu, HoArrow.map_map, hev, ← HoArrow.map_map]
      have key : ∀ {p q r : HoPoint hW} (e : p = q) (d : q ⟶ r),
          HoPoint.arrow d = HoPoint.arrow (eqToHom e ≫ d) := fun e d ↦ by
        subst e
        simp
      exact hd.symm.trans (key _ d)
  obtain ⟨u, hu₀, hu₁⟩ := lift P
  obtain ⟨v, hv₀, hv₁⟩ := lift Q
  exact comp_map_comm_of_section (intervalEnd hW hI 0) (intervalEnd hW hI 1) σ (hσ 0) (hσ 1)
    (fun f g e ↦ (bijective_intervalEnd_map _ _).1 e) w u v hu₀ hv₀ a b (hu₁ a ha) (hv₁ b hb)

/-- A commuting square may be read at equal objects with equal arrows. -/
theorem comp_eq_comp_congr {Z : SimplicialObject SSet.{0}} {hZ : IsSegalSpace Z}
    {p q r s p' q' r' s' : HoPoint hZ} (hp : p = p') (hq : q = q') (hr : r = r') (hs : s = s')
    {f : p ⟶ q} {g : q ⟶ s} {h : p ⟶ r} {k : r ⟶ s} {f' : p' ⟶ q'} {g' : q' ⟶ s'}
    {h' : p' ⟶ r'} {k' : r' ⟶ s'} (ef : HoPoint.arrow f = HoPoint.arrow f')
    (eg : HoPoint.arrow g = HoPoint.arrow g') (eh : HoPoint.arrow h = HoPoint.arrow h')
    (ek : HoPoint.arrow k = HoPoint.arrow k') : f ≫ g = h ≫ k ↔ f' ≫ g' = h' ≫ k' := by
  subst hp hq hr hs
  rw [HoPoint.arrow_injective ef, HoPoint.arrow_injective eg, HoPoint.arrow_injective eh,
    HoPoint.arrow_injective ek]

/-- The loop of a family over the circle, as a point of the space of paths. -/
abbrev circleLoop (x : ((W ⋙ ihom circle) _⦋0⦌) _⦋0⦌) : (pathSpace (W _⦋0⦌)) _⦋0⦌ :=
  ((circleRestrict W).app (op ⦋0⦌)).app (op ⦋0⦌) x

/-- The arrow of the loop of a family given by a map is the arrow of its path. -/
theorem pathSpaceArrow_circleRestrict [SSet.KanComplex (W _⦋0⦌)] (l : circle ⟶ W _⦋0⦌) :
    pathSpaceArrow (circleLoop (W := W) (Canon.ihomVertex l)) = pathArrow (circleProj ≫ l) := by
  rw [← pathSpaceArrow_ofHom]
  exact congrArg pathSpaceArrow (Canon.pre_app_ihomVertex circleProj l)

/-- At both ends of the interval a family over the circle has its value at the base point. -/
theorem intervalEnd_circleRestrict {hW : IsSegalSpace W}
    {hI : IsSegalSpace (W ⋙ ihom (Δ[1] : SSet.{0}))} {hK : IsSegalSpace (W ⋙ ihom circle)}
    (x : HoPoint hK) (i : Fin 2) :
    (intervalEnd hW hI i).obj ((HoPoint.map (circleRestrict W)).obj x) =
      (HoPoint.map (hZ' := hW) (evalPower W circleBase)).obj x :=
  congrArg HoPoint.mk (congrArg (fun t ↦ (t.app (op ⦋0⦌)).app (op ⦋0⦌) x.point)
    (circleRestrict_evalPower W i))

/-- The arrows of a morphism of families at both ends of the interval. -/
theorem arrow_intervalEnd_circleRestrict {hW : IsSegalSpace W}
    {hI : IsSegalSpace (W ⋙ ihom (Δ[1] : SSet.{0}))} {hK : IsSegalSpace (W ⋙ ihom circle)}
    {x y : HoPoint hK} (f : x ⟶ y) (i : Fin 2) :
    HoPoint.arrow ((intervalEnd hW hI i).map ((HoPoint.map (circleRestrict W)).map f)) =
      HoPoint.arrow ((HoPoint.map (hZ' := hW) (evalPower W circleBase)).map f) := by
  simp only [HoPoint.arrow_map, HoArrow.map_map, circleRestrict_evalPower]

variable {hW : IsSegalSpace W} {hK : IsSegalSpace (W ⋙ ihom circle)} {x y : HoPoint hK}
  (a : (HoPoint.map (hZ' := hW) (evalPower W circleBase)).obj x ⟶
    (HoPoint.map (hZ' := hW) (evalPower W circleBase)).obj x)
  (b : (HoPoint.map (hZ' := hW) (evalPower W circleBase)).obj y ⟶
    (HoPoint.map (hZ' := hW) (evalPower W circleBase)).obj y)

/-- **Morphisms of families commute with the monodromies** at the base point. -/
theorem monodromy_comm [SSet.KanComplex (W _⦋0⦌)]
    (ha : HoPoint.arrow a = (pathSpaceArrow (circleLoop x.point)).map (constMap W))
    (hb : HoPoint.arrow b = (pathSpaceArrow (circleLoop y.point)).map (constMap W)) (f : x ⟶ y) :
    a ≫ (HoPoint.map (hZ' := hW) (evalPower W circleBase)).map f =
      (HoPoint.map (hZ' := hW) (evalPower W circleBase)).map f ≫ b := by
  let hI := isSegalSpace_interval hW
  let r := HoPoint.map (hZ := hK) (hZ' := hI) (circleRestrict W)
  obtain ⟨a', ha'⟩ := HoPoint.exists_arrow_eq (hZ := hW) (HoPoint.arrow a)
    (p := (intervalEnd hW hI 0).obj (r.obj x)) (q := (intervalEnd hW hI 1).obj (r.obj x))
    (congrArg HoPoint.point (intervalEnd_circleRestrict x 0)).symm
    (congrArg HoPoint.point (intervalEnd_circleRestrict x 1)).symm
  obtain ⟨b', hb'⟩ := HoPoint.exists_arrow_eq (hZ := hW) (HoPoint.arrow b)
    (p := (intervalEnd hW hI 0).obj (r.obj y)) (q := (intervalEnd hW hI 1).obj (r.obj y))
    (congrArg HoPoint.point (intervalEnd_circleRestrict y 0)).symm
    (congrArg HoPoint.point (intervalEnd_circleRestrict y 1)).symm
  exact (comp_eq_comp_congr (intervalEnd_circleRestrict x 0) (intervalEnd_circleRestrict x 1)
    (intervalEnd_circleRestrict y 0) (intervalEnd_circleRestrict y 1) ha'
    (arrow_intervalEnd_circleRestrict f 1) (arrow_intervalEnd_circleRestrict f 0) hb').1
    (intervalEnd_comm (r.map f) a' (ha'.trans ha) b' (hb'.trans hb))


/-- Images of one class of arrows with equal arrows are one class, read between named ends. -/
theorem mk_map_eq_of_arrow_eq {Z Z' : SimplicialObject SSet.{0}} (φ ψ : Z ⟶ Z')
    {u v : (Z _⦋0⦌) _⦋0⦌} (t : (mapSpace Z u v) _⦋0⦌) {u' v' : (Z' _⦋0⦌) _⦋0⦌}
    (h₁ : (φ.app (op ⦋0⦌)).app (op ⦋0⦌) u = u') (h₂ : (φ.app (op ⦋0⦌)).app (op ⦋0⦌) v = v')
    (h₃ : (ψ.app (op ⦋0⦌)).app (op ⦋0⦌) u = u') (h₄ : (ψ.app (op ⦋0⦌)).app (op ⦋0⦌) v = v')
    (h : HoArrow.map φ ⟨u, v, SSet.π₀.mk t⟩ = HoArrow.map ψ ⟨u, v, SSet.π₀.mk t⟩)
    (hφ : (lift (SSet.const u) (SSet.const v) : Δ[0] ⟶ _) ≫
      (φ.app (op ⦋0⦌) ⊗ₘ φ.app (op ⦋0⦌)) = 𝟙 _ ≫ lift (SSet.const u') (SSet.const v'))
    (hψ : (lift (SSet.const u) (SSet.const v) : Δ[0] ⟶ _) ≫
      (ψ.app (op ⦋0⦌) ⊗ₘ ψ.app (op ⦋0⦌)) = 𝟙 _ ≫ lift (SSet.const u') (SSet.const v')) :
    SSet.π₀.mk ((hoPullback.map (φ.app (op ⦋1⦌)) (𝟙 Δ[0]) _ (by simp) hφ).app (op ⦋0⦌) t :
        (mapSpace Z' u' v') _⦋0⦌) =
      SSet.π₀.mk ((hoPullback.map (ψ.app (op ⦋1⦌)) (𝟙 Δ[0]) _ (by simp) hψ).app (op ⦋0⦌) t :
        (mapSpace Z' u' v') _⦋0⦌) := by
  subst h₁ h₂
  have key : ∀ {u'' v'' : (Z' _⦋0⦌) _⦋0⦌} (hu : (ψ.app (op ⦋0⦌)).app (op ⦋0⦌) u = u'')
      (hv : (ψ.app (op ⦋0⦌)).app (op ⦋0⦌) v = v'') (hψ' : (lift (SSet.const u) (SSet.const v) :
        Δ[0] ⟶ _) ≫ (ψ.app (op ⦋0⦌) ⊗ₘ ψ.app (op ⦋0⦌)) =
          𝟙 _ ≫ lift (SSet.const u'') (SSet.const v'')),
      (⟨u'', v'', SSet.π₀.mk ((hoPullback.map (ψ.app (op ⦋1⦌)) (𝟙 Δ[0]) _ (by simp) hψ').app
        (op ⦋0⦌) t)⟩ : HoArrow Z') = HoArrow.map ψ ⟨u, v, SSet.π₀.mk t⟩ := by
    intro u'' v'' hu hv hψ'
    subst hu hv
    exact congrArg (fun c ↦ (⟨_, _, c⟩ : HoArrow Z')) (SSet.mapπ₀_mk _ t).symm
  have e := (congrArg (fun c ↦ (⟨_, _, c⟩ : HoArrow Z')) (SSet.mapπ₀_mk _ t).symm).trans
    (h.trans (key h₃ h₄ hψ).symm)
  exact eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj e).2)).2

/-- **Morphisms at the base point which commute with the monodromies come from families.** -/
theorem exists_map_eq_of_monodromy_comm [SSet.KanComplex (W _⦋0⦌)]
    (ha : HoPoint.arrow a = (pathSpaceArrow (circleLoop x.point)).map (constMap W))
    (hb : HoPoint.arrow b = (pathSpaceArrow (circleLoop y.point)).map (constMap W))
    (θ : (HoPoint.map (hZ' := hW) (evalPower W circleBase)).obj x ⟶
      (HoPoint.map (hZ' := hW) (evalPower W circleBase)).obj y) (h : a ≫ θ = θ ≫ b) :
    ∃ f : x ⟶ y, (HoPoint.map (hZ' := hW) (evalPower W circleBase)).map f = θ := by
  let hI := isSegalSpace_interval hW
  let R := HoPoint.map (hZ := hK) (hZ' := hI) (circleRestrict W)
  let E := intervalEnd hW hI
  have hx := fun i ↦ intervalEnd_circleRestrict (hW := hW) (hI := hI) x i
  have hy := fun i ↦ intervalEnd_circleRestrict (hW := hW) (hI := hI) y i
  obtain ⟨θ₀, hθ₀⟩ := HoPoint.exists_arrow_eq (hZ := hW) (HoPoint.arrow θ)
    (p := (E 0).obj (R.obj x)) (q := (E 0).obj (R.obj y))
    (congrArg HoPoint.point (hx 0)).symm (congrArg HoPoint.point (hy 0)).symm
  obtain ⟨θ₁, hθ₁⟩ := HoPoint.exists_arrow_eq (hZ := hW) (HoPoint.arrow θ)
    (p := (E 1).obj (R.obj x)) (q := (E 1).obj (R.obj y))
    (congrArg HoPoint.point (hx 1)).symm (congrArg HoPoint.point (hy 1)).symm
  obtain ⟨a', ha'⟩ := HoPoint.exists_arrow_eq (hZ := hW) (HoPoint.arrow a)
    (p := (E 0).obj (R.obj x)) (q := (E 1).obj (R.obj x))
    (congrArg HoPoint.point (hx 0)).symm (congrArg HoPoint.point (hx 1)).symm
  obtain ⟨b', hb'⟩ := HoPoint.exists_arrow_eq (hZ := hW) (HoPoint.arrow b)
    (p := (E 0).obj (R.obj y)) (q := (E 1).obj (R.obj y))
    (congrArg HoPoint.point (hy 0)).symm (congrArg HoPoint.point (hy 1)).symm
  obtain ⟨w, hw⟩ := (bijective_intervalEnd_map (R.obj x) (R.obj y)).2 θ₀
  have hcomm := intervalEnd_comm w a' (ha'.trans ha) b' (hb'.trans hb)
  have hsq : a' ≫ θ₁ = θ₀ ≫ b' :=
    (comp_eq_comp_congr (hx 0) (hx 1) (hy 0) (hy 1) ha' hθ₁ hθ₀ hb').2 h
  have : IsIso a' := HoPoint.IsPath.isIso
    ⟨pathSpaceArrow (R.obj x).point, src_pathSpaceArrow _, tgt_pathSpaceArrow _,
      (ha'.trans ha).symm⟩
  have hw₁ : (E 1).map w = θ₁ := (cancel_epi a').1 ((hw ▸ hcomm).trans hsq.symm)
  have e₀ := congrArg HoPoint.arrow hw
  have e₁ := congrArg HoPoint.arrow hw₁
  obtain ⟨w, rfl⟩ :=
    SSet.π₀.mk_surjective (w : SSet.π₀ (mapSpace _ (R.obj x).point (R.obj y).point))
  let ev (i : Fin 2) := evalPower W (SSet.stdSimplex.obj₀Equiv.symm i)
  let z (i : Fin 2) (v : HoPoint hK) : (W _⦋0⦌) _⦋0⦌ := ((ev i).app (op ⦋0⦌)).app (op ⦋0⦌)
    (((circleRestrict W).app (op ⦋0⦌)).app (op ⦋0⦌) v.point)
  have hp : ∀ v : HoPoint hK, z 0 v = z 1 v := fun v ↦
    congrArg HoPoint.point ((intervalEnd_circleRestrict (hW := hW) (hI := hI) v 0).trans
      (intervalEnd_circleRestrict (hW := hW) (hI := hI) v 1).symm)
  let x₀ : (W _⦋0⦌) _⦋0⦌ := z 0 x
  let y₀ : (W _⦋0⦌) _⦋0⦌ := z 0 y
  have hm : ∀ i, (lift (SSet.const (((circleRestrict W).app (op ⦋0⦌)).app (op ⦋0⦌) x.point))
      (SSet.const (((circleRestrict W).app (op ⦋0⦌)).app (op ⦋0⦌) y.point)) : Δ[0] ⟶ _) ≫
        ((ev i).app (op ⦋0⦌) ⊗ₘ (ev i).app (op ⦋0⦌)) =
      𝟙 _ ≫ lift (SSet.const x₀) (SSet.const y₀) := fun i ↦ by
    rw [Category.id_comp, lift_map, SSet.const_comp, SSet.const_comp]
    fin_cases i
    exacts [rfl, congrArg₂ lift (congrArg SSet.const (hp x).symm)
      (congrArg SSet.const (hp y).symm)]
  have hdeq := IsFibredEqualizer.hoPullback
    (fP := lift ((W ⋙ ihom circle).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      ((W ⋙ ihom circle).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))
    (gP := lift (SSet.const x.point) (SSet.const y.point))
    (fX := lift (W.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (W.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))
    (gX := lift (SSet.const x₀) (SSet.const y₀))
    (fL := lift ((W ⋙ ihom (Δ[1] : SSet.{0})).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      ((W ⋙ ihom (Δ[1] : SSet.{0})).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))
    (gL := lift (SSet.const (((circleRestrict W).app (op ⦋0⦌)).app (op ⦋0⦌) x.point))
      (SSet.const (((circleRestrict W).app (op ⦋0⦌)).app (op ⦋0⦌) y.point)))
    (isFibredEqualizer_circleRestrict W (op ⦋1⦌) (hW.1 1)) isFibredEqualizer_stdSimplex_zero
    ((isFibredEqualizer_circleRestrict W (op ⦋0⦌) (hW.1 0)).tensor
      (isFibredEqualizer_circleRestrict W (op ⦋0⦌) (hW.1 0)))
    (by ext : 1 <;> simp only [Category.assoc, tensorHom_fst, tensorHom_snd, lift_fst, lift_snd,
        lift_fst_assoc, lift_snd_assoc] <;> exact (circleRestrict W).naturality _)
    (by simp [SSet.const_comp])
    (by ext : 1 <;> simp only [Category.assoc, tensorHom_fst, tensorHom_snd, lift_fst, lift_snd,
        lift_fst_assoc, lift_snd_assoc] <;> exact (ev 0).naturality _)
    (hm 0)
    (by ext : 1 <;> simp only [Category.assoc, tensorHom_fst, tensorHom_snd, lift_fst, lift_snd,
        lift_fst_assoc, lift_snd_assoc] <;> exact (ev 1).naturality _)
    (hm 1)
  have e : HoPoint.arrow ((E 0).map (SSet.π₀.mk w : R.obj x ⟶ R.obj y)) =
      HoPoint.arrow ((E 1).map (SSet.π₀.mk w : R.obj x ⟶ R.obj y)) :=
    e₀.trans (hθ₀.trans (hθ₁.symm.trans e₁.symm))
  obtain ⟨f, hf⟩ := hdeq.exists_π₀_eq w (mk_map_eq_of_arrow_eq (ev 0) (ev 1) w rfl rfl
    (hp x).symm (hp y).symm e (hm 0) (hm 1))
  refine ⟨SSet.π₀.mk f, HoPoint.arrow_injective ?_⟩
  refine (arrow_intervalEnd_circleRestrict (hI := hI) _ 0).symm.trans (Eq.trans ?_ (e₀.trans hθ₀))
  refine congrArg (fun c ↦ HoPoint.arrow ((E 0).map c)) ?_
  exact (SSet.mapπ₀_mk _ _).trans hf

end FusionFieldTheory
