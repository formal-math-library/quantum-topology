import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.TrivialFibration
import Canon.Bridge.Proofs.InfinityCat.Directions.Cells
import Canon.Bridge.Proofs.InfinityCat.ExteriorProduct.EquivalenceLifting
import Canon.InfinityCat.LinearFunctors
import Canon.Lemmas.InfinityCat.CompositeTrivialFibration
import Canon.Lemmas.InfinityCat.FibrewiseTrivialFibration
import Canon.Lemmas.InfinityCat.LeftModuleConservative
import Canon.Lemmas.InfinityCat.LinearTransform.Spans

/-!
# Spans are trivially fibred over their ends when the associated functors split

Let `p : X ⟶ S` be a coCartesian fibration and `u, v : T ⟶ S^Δ[1]` families of edges with the same
starts.  If, at every vertex of `T`, the functors associated to the two edges together form an
equivalence from the fibre over the start to the product of the fibres over the ends, then the
spans of coCartesian edges over `(u, v)` are trivially fibred over the pairs of their ends: a pair
of objects over the ends has a contractible space of objects over the start that they are pushed
forward from.

## Main results

* `InfinityCat.edgeSpans.isIsofibration_fibreMap_toEnds`
* `InfinityCat.edgeSpans.rlp_toEnds`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace InfinityCat

variable {X X' S T : SSet.{u}}

/-- The maps of fibres of a trivial fibration over the base are trivial fibrations. -/
theorem rlp_fibreMap {φ : X' ⟶ X} (hφ : (MorphismProperty.monomorphisms SSet.{u}).rlp φ)
    {q : X' ⟶ S} {p : X ⟶ S} (h : φ ≫ p = q) (s : S _⦋0⦌) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (fibreMap φ h s) := by
  subst h
  have : fibreMap φ rfl s = fibreComp φ p s := by
    rw [← cancel_mono (fibre p s).ι]
    rfl
  rw [this]
  exact rlp_fibreComp hφ p s

/-- A map of fibres followed by the inclusion. -/
theorem fibreMap_ι_comp {φ : X' ⟶ X} {q : X' ⟶ S} {p : X ⟶ S} (h : φ ≫ p = q) (s : S _⦋0⦌) :
    fibreMap φ h s ≫ (fibre p s).ι = (fibre q s).ι ≫ φ :=
  Subcomplex.lift_ι _ _

/-- A family of coCartesian edges over an edge of the base, out of the whole fibre over its start,
exhibits the functor given by its ends as associated to the edge. -/
theorem isAssociatedFunctor_of_family {p : X ⟶ S} {s s' : S _⦋0⦌} {e : Edge s s'}
    (z : (fibre p s : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X)
    (hz : ∀ k, IsCoCartesianEdge p (ihomEdge (z.app _ k)))
    (a : ((ihom (Δ[1] : SSet.{u})).obj S) _⦋0⦌)
    (hza : z ≫ (ihom (Δ[1] : SSet.{u})).map p = SSet.const a) (he : e.edge = ihomEdge a)
    (F : (fibre p s : SSet.{u}) ⟶ fibre p s')
    (hz₀ : z ≫ arrowEnd X 0 = (fibre p s).ι) (hz₁ : z ≫ arrowEnd X 1 = F ≫ (fibre p s').ι) :
    IsAssociatedFunctor p e F := by
  refine ⟨lift (snd _ _) (fst _ _) ≫ MonoidalClosed.uncurry z, ⟨?_, fun k => ?_⟩, ?_, ?_⟩
  · rw [Category.assoc, ← MonoidalClosed.uncurry_natural_right, hza,
      MonoidalClosed.uncurry_eq, he, ihomEdge, Equiv.symm_apply_apply, lift_whiskerLeft_assoc,
      comp_const, ← Category.assoc, comp_lift, Category.comp_id, comp_const]
  · rw [← Category.assoc, comp_lift, lift_snd, lift_fst, ← ihomEdge_app]
    exact hz _
  · rw [← hz₀, ← Category.assoc, comp_lift, ι₀_fst, ι₀_snd, lift_const_uncurry]
  · rw [← hz₁, ← Category.assoc, comp_lift, ι₁_fst, ι₁_snd, lift_const_uncurry]

namespace edgeSpans

variable {p : X ⟶ S} {u v : T ⟶ (ihom (Δ[1] : SSet.{u})).obj S}
  (h : u ≫ arrowEnd S 0 = v ≫ arrowEnd S 0)

/-- The second edge of a vertex of the family, out of the start of the first. -/
noncomputable def rightEdge (t : T _⦋0⦌) :
    Edge ((arrowEnd S 0).app _ (u.app _ t)) ((arrowEnd S 1).app _ (v.app _ t)) :=
  Edge.mk (arrowOf (v.app _ t)).edge
    ((arrowOf (v.app _ t)).src_eq.trans
      (congrArg (fun m : T ⟶ S => m.app _ t) h).symm)
    (arrowOf (v.app _ t)).tgt_eq

/-- An invertible edge out of an end of a coCartesian edge over a fixed edge moves that edge along
a degenerate edge at its start. -/
theorem exists_move_end [Quasicategory S] (hp : IsCoCartesianFibration p)
    (L : ((ihom (Δ[1] : SSet.{u})).obj X) _⦋0⦌) (hL : IsCoCartesianEdge p (ihomEdge L))
    (ε : Δ[1] ⟶ X) (hε₀ : stdSimplex.δ (1 : Fin 2) ≫ ε =
      SSet.yonedaEquiv.symm ((arrowEnd X 1).app _ L))
    (hεp : ε ≫ p = SSet.const (p.app _ ((arrowEnd X 1).app _ L)))
    (hεc : IsCoCartesianEdge p (SSet.yonedaEquiv ε)) :
    ∃ k : Δ[1] ⟶ (ihom (Δ[1] : SSet.{u})).obj X,
      k.app _ (stdSimplex.obj₀Equiv.symm 0) = L ∧
        k ≫ (ihom (Δ[1] : SSet.{u})).map p =
          SSet.const (((ihom (Δ[1] : SSet.{u})).map p).app _ L) ∧
        k ≫ arrowEnd X 0 = SSet.const ((arrowEnd X 0).app _ L) ∧
        k ≫ arrowEnd X 1 = ε ∧ ∀ x, IsCoCartesianEdge p (ihomEdge (k.app _ x)) := by
  have := hp.1
  let l : Δ[1] ⟶ X := SSet.yonedaEquiv.symm (ihomEdge L)
  let o : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let H : Δ[0] ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{u})).obj S :=
    MonoidalClosed.curry (snd _ _ ≫ snd _ _ ≫ l ≫ p)
  let s₀ : X _⦋0⦌ := (arrowEnd X 0).app _ L
  let g₀ : Δ[0] ⟶ (ihom (Δ[1] : SSet.{u})).obj X :=
    MonoidalClosed.curry (fst _ _ ≫ SSet.const s₀)
  let g₁ : Δ[0] ⟶ (ihom (Δ[1] : SSet.{u})).obj X := MonoidalClosed.curry (fst _ _ ≫ ε)
  let G : ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) ⊗ Δ[1] ⟶
      (ihom (Δ[1] : SSet.{u})).obj X :=
    fst _ _ ≫ Subcomplex.isInitialBot.to _
  have hbot : ∀ {Z : SSet.{u}} (f g : ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) ⊗ Δ[1] ⟶ Z),
      f = g := fun f g => by ext d y; exact y.1.2.elim
  have hend : ∀ i : Fin 2, SSet.const (stdSimplex.obj₀Equiv.symm i) ≫ l =
      SSet.const (X := (Δ[0] : SSet.{u})) ((arrowEnd X i).app _ L) := fun i => by
    rw [SSet.const_comp]
    congr 1
    have e₁ := (arrowOf L).src_eq
    have e₂ := (arrowOf L).tgt_eq
    rw [arrowOf_edge] at e₁ e₂
    fin_cases i
    · exact (yonedaEquiv_symm_app_zero _).trans e₁
    · exact (yonedaEquiv_symm_app_one _).trans e₂
  have hι : ∀ i : Fin 2, (if i = 0 then ι₀ else ι₁ : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[1]) ≫ snd _ _ =
      SSet.const (stdSimplex.obj₀Equiv.symm i) := fun i => by
    fin_cases i <;> simp
  have hside : ∀ (i : Fin 2) (w : Δ[1] ⟶ X), w ≫ p = SSet.const (p.app _ ((arrowEnd X i).app _ L)) →
      MonoidalClosed.curry (fst _ _ ≫ w : Δ[1] ⊗ Δ[0] ⟶ X) ≫ (ihom (Δ[1] : SSet.{u})).map p =
        (if i = 0 then ι₀ else ι₁) ≫ H := fun i w hw => by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry,
      MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, whiskerLeft_snd_assoc,
      reassoc_of% hι, reassoc_of% hend, Category.assoc, hw, comp_const, SSet.const_comp,
      comp_const]
  have hsd : ∀ (i : Fin 2) (w : Δ[1] ⟶ X),
      MonoidalClosed.curry (fst _ _ ≫ w : Δ[1] ⊗ Δ[0] ⟶ X) ≫ arrowEnd X i =
        SSet.const (w.app _ (stdSimplex.obj₀Equiv.symm i)) := fun i w => by
    rw [curry_arrowEnd, lift_fst_assoc, SSet.const_comp]
  obtain ⟨Q, -, hQ₀, hQ₁, hQp, hQs, hQc⟩ := hp.exists_squares ⊥ H (snd _ _ ≫ l) g₀ g₁ G
    (by rw [curry_arrowEnd, ← Category.assoc, lift_snd, Category.id_comp, Category.assoc])
    (hside 0 _ (by rw [SSet.const_comp]))
    (hside 1 ε hεp)
    (hbot _ _)
    (by
      rw [hsd, ← Category.assoc]
      simp only [Fin.isValue, ι₀_snd]
      rw [hend, const_app_vertex])
    (by
      rw [hsd, ← Category.assoc]
      simp only [Fin.isValue, ι₁_snd]
      rw [hend]
      congr 1
      have := congrArg SSet.yonedaEquiv hε₀
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply] at this
      rw [← this, ← yonedaEquiv_symm_app_zero, Equiv.symm_apply_apply])
    (hbot _ _) (by ext d y; exact y.2.elim) (by ext d y; exact y.2.elim)
    (fun x => by
      rw [ihomEdge_app, MonoidalClosed.uncurry_curry, lift_fst_assoc, Category.id_comp,
        SSet.yonedaEquiv_const_one]
      exact isCoCartesianEdge_σ hp.1 _)
    (fun x => by
      rw [ihomEdge_app, MonoidalClosed.uncurry_curry, lift_fst_assoc, Category.id_comp]
      exact hεc)
  let c : Δ[1] ⊗ Δ[1] ⟶ Δ[1] ⊗ (Δ[0] ⊗ Δ[1]) :=
    lift (snd _ _) (lift (SSet.const o) (fst _ _))
  let k : Δ[1] ⟶ (ihom (Δ[1] : SSet.{u})).obj X :=
    MonoidalClosed.curry (c ≫ MonoidalClosed.uncurry Q)
  have hkp : k ≫ (ihom (Δ[1] : SSet.{u})).map p =
      SSet.const (((ihom (Δ[1] : SSet.{u})).map p).app _ L) := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry, Category.assoc,
      ← MonoidalClosed.uncurry_natural_right, hQp, MonoidalClosed.uncurry_curry]
    have e : SSet.const ((((ihom (Δ[1] : SSet.{u})).map p).app _ L)) =
        SSet.const (X := (Δ[1] : SSet.{u})) L ≫ (ihom (Δ[1] : SSet.{u})).map p :=
      (SSet.const_comp _ _).symm
    rw [e, MonoidalClosed.uncurry_natural_right]
    have e' : MonoidalClosed.uncurry (SSet.const L : Δ[1] ⟶ (ihom (Δ[1] : SSet.{u})).obj X) =
        fst _ _ ≫ l := by
      have := congrArg SSet.yonedaEquiv.symm (Eq.refl (ihomEdge L))
      rw [MonoidalClosed.uncurry_eq]
      conv_rhs => rw [show l = lift (𝟙 Δ[1]) (SSet.const L) ≫ (ihom.ev _).app X from
        Equiv.symm_apply_apply _ _]
      rw [← Category.assoc, comp_lift, Category.comp_id, comp_const]
      congr 1
    rw [e', Category.assoc]
    simp [c]
  have hk₀ : k ≫ arrowEnd X 0 = SSet.const s₀ := by
    rw [curry_arrowEnd]
    have := congrArg (fun m => lift (𝟙 _) (SSet.const o) ≫ MonoidalClosed.uncurry m) hQ₀
    simp only [MonoidalClosed.uncurry_natural_left, g₀, MonoidalClosed.uncurry_curry,
      lift_fst_assoc, Category.id_comp] at this
    refine Eq.trans ?_ this
    ext d y
    rfl
  have hk₁ : k ≫ arrowEnd X 1 = ε := by
    rw [curry_arrowEnd]
    have := congrArg (fun m => lift (𝟙 _) (SSet.const o) ≫ MonoidalClosed.uncurry m) hQ₁
    simp only [MonoidalClosed.uncurry_natural_left, g₁, MonoidalClosed.uncurry_curry,
      lift_fst_assoc, Category.id_comp] at this
    refine Eq.trans ?_ this
    ext d y
    rfl
  let e₁ : ((Δ[0] : SSet.{u}) ⊗ Δ[1]) _⦋1⦌ :=
    ((Δ[0] : SSet.{u}).σ 0 o, stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
  have hL₀ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[0] ⊗ Δ[1] : SSet.{u})) ≫
      MonoidalClosed.uncurry Q = snd _ _ ≫ l := by rw [lift_const_uncurry, hQs]
  have hbottom : (MonoidalClosed.uncurry Q).app _
      ((Δ[1] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm 0), e₁) = ihomEdge L := by
    refine Eq.trans ?_ ((ConcreteCategory.congr_hom (NatTrans.congr_app hL₀ _) e₁).trans
      (yonedaEquiv_symm_app_id _))
    refine congrArg ((MonoidalClosed.uncurry Q).app _) (Prod.ext ?_ rfl)
    exact SSet.stdSimplex.ext _ _ fun _ => rfl
  have hkx : ∀ i : Fin 2, ihomEdge (k.app _ (stdSimplex.obj₀Equiv.symm i)) =
      (MonoidalClosed.uncurry Q).app _
        ((Δ[1] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm i), e₁) := fun i => by
    rw [ihomEdge_app, MonoidalClosed.uncurry_curry, ← Category.assoc, SSet.yonedaEquiv_comp]
    refine congrArg ((MonoidalClosed.uncurry Q).app _) (Prod.ext ?_ (Prod.ext ?_ ?_))
    · exact SSet.stdSimplex.ext _ _ fun _ => rfl
    · exact SSet.stdSimplex.ext _ _ fun _ => rfl
    · rfl
  have hk0 : k.app _ (stdSimplex.obj₀Equiv.symm 0) = L := by
    refine SSet.yonedaEquiv.symm.injective (MonoidalClosed.uncurry_injective ?_)
    have hE := (hkx 0).trans hbottom
    rw [ihomEdge, ihomEdge] at hE
    have hE' := SSet.yonedaEquiv.injective hE
    have key : ∀ z : ((ihom (Δ[1] : SSet.{u})).obj X) _⦋0⦌,
        MonoidalClosed.uncurry (SSet.yonedaEquiv.symm z) =
          fst _ _ ≫ lift (𝟙 Δ[1]) (SSet.const z) ≫ (ihom.ev _).app X := fun z => by
      have hz : SSet.yonedaEquiv.symm z = SSet.const z :=
        SSet.yonedaEquiv.symm_apply_eq.2 (SSet.yonedaEquiv_const z).symm
      rw [hz, MonoidalClosed.uncurry_eq, ← Category.assoc, comp_lift, Category.comp_id, comp_const]
      congr 1
    rw [key, key, hE']
  refine ⟨k, hk0, hkp, hk₀, hk₁, fun x => ?_⟩
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
  fin_cases i
  · exact (congrArg (IsCoCartesianEdge p) (congrArg ihomEdge hk0)).mpr hL
  · rw [hkx]
    refine isCoCartesianEdge_end_one hp.1 (MonoidalClosed.uncurry Q) e₁ (fun j => ?_) ?_
    · have := hQc ((Δ[0] ⊗ Δ[1] : SSet.{u}).δ j e₁)
      rwa [ihomEdge_app, SSet.yonedaEquiv_comp, yonedaEquiv_lift_id_const] at this
    · rw [hbottom]
      exact hL

include h

variable [Quasicategory S] [Quasicategory T]

omit [Quasicategory T] in
/-- On the fibres over a vertex of the family the map to the ends is an isofibration. -/
theorem isIsofibration_fibreMap_toEnds (hp : IsCoCartesianFibration p) (t : T _⦋0⦌) :
    IsIsofibration (fibreMap (toEnds p u v) (toEnds_base p u v) t) := by
  have := hp.1
  have : Quasicategory X := quasicategory_of_innerFibration p
  have hb := isCoCartesianFibration_base h hp
  have := hb.1
  have hE : IsCoCartesianFibration (pullback.snd (p ⊗ₘ p) _ : spanEnds p u v ⟶ T) :=
    IsCoCartesianFibration.of_isPullback (IsPullback.of_hasPullback _ _) (hp.tensorHom hp)
  have := hE.1
  have := quasicategory_fibre (base p u v) t
  have := quasicategory_fibre (pullback.snd (p ⊗ₘ p) _ : spanEnds p u v ⟶ T) t
  refine ⟨inferInstance, inferInstance, ?_, fun x y f hf => ?_⟩
  · refine ⟨fun A₀ B₀ f₀ hf₀ => ⟨fun {a b} sq => ?_⟩⟩
    have := (innerFibration_toEnds h hp).mem f₀ hf₀
    have sq' : CommSq (a ≫ (fibre (base p u v) t).ι) f₀ (toEnds p u v) (b ≫ (fibre _ t).ι) :=
      ⟨by rw [Category.assoc, ← fibreMap_ι_comp (toEnds_base p u v), reassoc_of% sq.w]⟩
    have hl : sq'.lift ≫ base p u v = SSet.const t :=
      (congrArg (sq'.lift ≫ ·) (toEnds_base p u v)).symm.trans (by
        rw [reassoc_of% sq'.fac_right, fibre_ι_comp, comp_const])
    refine ⟨⟨⟨Subcomplex.lift sq'.lift (range_le_fibre _ _ _ hl), ?_, ?_⟩⟩⟩
    · rw [← cancel_mono (fibre (base p u v) t).ι, Category.assoc, Subcomplex.lift_ι,
        sq'.fac_left]
    · rw [← cancel_mono (fibre _ t).ι, Category.assoc, fibreMap_ι_comp, ← Category.assoc,
        Subcomplex.lift_ι, sq'.fac_right]
  · -- the two edges at the ends
    obtain ⟨I⟩ := hf
    let f' := f.map ((fibre _ t).ι ≫ pullback.fst (p ⊗ₘ p) _)
    have hside : ∀ (q : X ⊗ X ⟶ X) (w : edgeSpans p u v ⟶ (ihom (Δ[1] : SSet.{u})).obj X)
        (g : T ⟶ (ihom (Δ[1] : SSet.{u})).obj S),
        toEnds p u v ≫ pullback.fst _ _ ≫ q = w ≫ arrowEnd X 1 →
        (pullback.fst _ _ : spanEnds p u v ⟶ X ⊗ X) ≫ q ≫ p =
          pullback.snd _ _ ≫ g ≫ arrowEnd S 1 →
        w ≫ (ihom (Δ[1] : SSet.{u})).map p = base p u v ≫ g →
        (∀ z, IsCoCartesianEdge p (ihomEdge (w.app _ z))) →
        ∃ k : Δ[1] ⟶ (ihom (Δ[1] : SSet.{u})).obj X,
          k.app _ (stdSimplex.obj₀Equiv.symm 0) = w.app _ x.1 ∧
            k ≫ (ihom (Δ[1] : SSet.{u})).map p = SSet.const t ≫ g ∧
            k ≫ arrowEnd X 0 = SSet.const ((arrowEnd X 0).app _ (w.app _ x.1)) ∧
            k ≫ arrowEnd X 1 = SSet.yonedaEquiv.symm
              (((fibre (pullback.snd (p ⊗ₘ p) _ : spanEnds p u v ⟶ T) t).ι ≫
                pullback.fst _ _ ≫ q).app _ f.edge) ∧
            ∀ z, IsCoCartesianEdge p (ihomEdge (k.app _ z)) := by
      intro q w g hw hg hwg hwc
      let m := (fibre (pullback.snd (p ⊗ₘ p) _ : spanEnds p u v ⟶ T) t).ι ≫
        pullback.fst _ _ ≫ q
      have hmp : m ≫ p = SSet.const ((arrowEnd S 1).app _ (g.app _ t)) := by
        simp only [m, Category.assoc]
        rw [hg, ← Category.assoc, fibre_ι_comp, ← Category.assoc, SSet.const_comp,
          SSet.const_comp]
      have hbx : (base p u v).app _ x.1 = t :=
        congrArg (fun φ : (fibre (base p u v) t : SSet.{u}) ⟶ T => φ.app _ x)
          (fibre_ι_comp (base p u v) t) |>.trans (const_app_vertex _ _)
      have hwx : (arrowEnd X 1).app _ (w.app _ x.1) =
          m.app _ ((fibreMap (toEnds p u v) (toEnds_base p u v) t).app _ x) :=
        (congrArg (fun φ : edgeSpans p u v ⟶ X => φ.app _ x.1) hw).symm
      have hpx : ((ihom (Δ[1] : SSet.{u})).map p).app _ (w.app _ x.1) = g.app _ t :=
        (congrArg (fun φ : edgeSpans p u v ⟶ (ihom (Δ[1] : SSet.{u})).obj S => φ.app _ x.1)
          hwg).trans (congrArg (fun z => g.app _ z) hbx)
      obtain ⟨k, hk, hkp, hk₀, hk₁, hkc⟩ := exists_move_end hp (w.app _ x.1) (hwc x.1)
        (SSet.yonedaEquiv.symm (m.app _ f.edge)) (by
          rw [stdSimplex.δ_comp_yonedaEquiv_symm, ← δ_naturality_apply, f.src_eq, hwx])
        (by
          rw [← SSet.yonedaEquiv_symm_comp, Category.assoc, hmp, comp_const, hwx]
          congr 1
          exact ((congrArg (fun φ : (fibre (pullback.snd (p ⊗ₘ p) _ : spanEnds p u v ⟶ T) t :
            SSet.{u}) ⟶ S => φ.app _ ((fibreMap (toEnds p u v) (toEnds_base p u v) t).app _ x))
            hmp).trans (const_app_vertex _ _)).symm)
        (by
          rw [Equiv.apply_symm_apply]
          exact isCoCartesianEdge_of_isInvertibleEdge hp.1 (f.map m) ⟨(I.map m).ofEq rfl⟩)
      exact ⟨k, hk, by rw [hkp, hpx, SSet.const_comp], hk₀, hk₁, hkc⟩
    have hcond := pullback.condition (f := p ⊗ₘ p)
      (g := CartesianMonoidalCategory.lift (u ≫ arrowEnd S 1) (v ≫ arrowEnd S 1))
    obtain ⟨l, hl, hlp, hl₀, hl₁, hlc⟩ := hside (fst X X) (left p u v) u (toEnds_left p u v)
      (by rw [← tensorHom_fst p p, reassoc_of% hcond, lift_fst])
      (left_map p u v) (isCoCartesianEdge_left p u v)
    obtain ⟨r, hr, hrp, hr₀, hr₁, hrc⟩ := hside (snd X X) (right p u v) v (toEnds_right p u v)
      (by rw [← tensorHom_snd p p, reassoc_of% hcond, lift_snd])
      (right_map p u v) (isCoCartesianEdge_right p u v)
    obtain ⟨σ, hσl, hσr, hσb⟩ := exists_lift p u v (SSet.const t) l r hlp hrp
      (hl₀.trans ((congrArg SSet.const (congrArg (fun φ : edgeSpans p u v ⟶ X => φ.app _ x.1)
        (left_start p u v))).trans hr₀.symm)) hlc hrc
    let σ' : Δ[1] ⟶ (fibre (base p u v) t : SSet.{u}) :=
      Subcomplex.lift σ (range_le_fibre _ _ _ hσb)
    have hsrc : σ'.app _ (stdSimplex.obj₀Equiv.symm 0) = x := by
      apply Subtype.ext
      refine SSet.yonedaEquiv.symm.injective (hom_ext p u v ?_ ?_ ?_)
      · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, ← hl, ← hσl]
        rfl
      · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, ← hr, ← hσr]
        rfl
      · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
        refine congrArg SSet.yonedaEquiv.symm (Eq.trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app hσb _) (stdSimplex.obj₀Equiv.symm 0)) ?_)
        exact (congrArg (fun φ : (fibre (base p u v) t : SSet.{u}) ⟶ T => φ.app _ x)
          (fibre_ι_comp (base p u v) t)).symm
    let e : Edge x ((fibre (base p u v) t : SSet.{u}).δ 0 (SSet.yonedaEquiv σ')) :=
      Edge.mk (SSet.yonedaEquiv σ') (by
        rw [← hsrc, ← yonedaEquiv_symm_app_zero, Equiv.symm_apply_apply]) rfl
    refine ⟨_, e, ?_, ?_⟩
    · have hF := isCategoricalEquivalence_of_rlp
        (rlp_fibreMap (rlp_start h hp) (p := pullback.snd _ _) (q := base p u v)
          (start_snd p u v) t)
      refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' e.edge) rfl
        ((hF.isEquivalenceEdge_app_iff e.edge).1 ?_)
      refine isEquivalenceEdge_of_edge_eq
        (e := Edge.id ((fibreMap (start p u v) (start_snd p u v) t).app _ x)) ?_
        ⟨Edge.InvStruct.invStructId _⟩
      refine SSet.yonedaEquiv.symm.injective (Eq.symm ?_)
      change SSet.yonedaEquiv.symm
        ((fibreMap (start p u v) (start_snd p u v) t).app _ e.edge) = _
      rw [← cancel_mono (fibre _ t).ι, ← SSet.yonedaEquiv_symm_comp,
        show SSet.yonedaEquiv.symm e.edge = σ' from Equiv.symm_apply_apply _ _, Category.assoc]
      rw [fibreMap_ι_comp, SSet.yonedaEquiv_symm_comp]
      apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, start_fst, ← Category.assoc,
          Subcomplex.lift_ι, reassoc_of% hσl, hl₀, SSet.yonedaEquiv_symm_comp]
        refine SSet.yonedaEquiv.injective ?_
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_const_one, Edge.id_edge,
          σ_naturality_apply, σ_naturality_apply]
        refine congrArg (X.σ 0) ?_
        exact (congrArg (fun φ : edgeSpans p u v ⟶ X => φ.app _ x.1)
          (start_fst p u v)).symm
      · rw [Category.assoc, Category.assoc, start_snd, ← Category.assoc,
          Subcomplex.lift_ι, hσb, SSet.yonedaEquiv_symm_comp]
        refine SSet.yonedaEquiv.injective ?_
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_const_one, Edge.id_edge,
          σ_naturality_apply, σ_naturality_apply]
        refine congrArg (T.σ 0) ?_
        exact ((congrArg (fun φ : edgeSpans p u v ⟶ T => φ.app _ x.1)
          (start_snd p u v)).trans
            ((congrArg (fun φ : (fibre (base p u v) t : SSet.{u}) ⟶ T => φ.app _ x)
              (fibre_ι_comp (base p u v) t)).trans (const_app_vertex _ _))).symm
    · refine SSet.yonedaEquiv.symm.injective ?_
      rw [← cancel_mono (fibre _ t).ι, ← SSet.yonedaEquiv_symm_comp,
        show SSet.yonedaEquiv.symm e.edge = σ' from Equiv.symm_apply_apply _ _, Category.assoc,
        fibreMap_ι_comp, SSet.yonedaEquiv_symm_comp, ← Category.assoc, Subcomplex.lift_ι]
      apply pullback.hom_ext
      · apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, Category.assoc, toEnds_left, reassoc_of% hσl, hl₁,
            SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
          rfl
        · rw [Category.assoc, Category.assoc, toEnds_right, reassoc_of% hσr, hr₁,
            SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
          rfl
      · rw [Category.assoc, toEnds_base, hσb, ← SSet.yonedaEquiv_symm_comp f.edge,
          Category.assoc, fibre_ι_comp, comp_const]

/-- **Spans are trivially fibred over their ends** if the functors associated to the two edges
split the fibre over the start. -/
theorem rlp_toEnds (hp : IsCoCartesianFibration p)
    (hsplit : ∀ (t : T _⦋0⦌) (F : (fibre p ((arrowEnd S 0).app _ (u.app _ t)) : SSet.{u}) ⟶
        fibre p ((arrowEnd S 1).app _ (u.app _ t)))
      (G : (fibre p ((arrowEnd S 0).app _ (u.app _ t)) : SSet.{u}) ⟶
        fibre p ((arrowEnd S 1).app _ (v.app _ t))),
      IsAssociatedFunctor p (arrowOf (u.app _ t)) F → IsAssociatedFunctor p (rightEdge h t) G →
      IsCategoricalEquivalence_o (lift F G)) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (toEnds p u v) := by
  have := hp.1
  have : Quasicategory X := quasicategory_of_innerFibration p
  have hb := isCoCartesianFibration_base h hp
  have hE : IsCoCartesianFibration (pullback.snd (p ⊗ₘ p) _ : spanEnds p u v ⟶ T) :=
    IsCoCartesianFibration.of_isPullback (IsPullback.of_hasPullback _ _) (hp.tensorHom hp)
  have := innerFibration_toEnds h hp
  refine rlp_monomorphisms_of_fibrewise (toEnds_base p u v) hb hE
    (fun e he => isCoCartesianEdge_toEnds h hp he) fun t => ?_
  have := hb.1
  have := hE.1
  have := quasicategory_fibre (base p u v) t
  have := quasicategory_fibre (pullback.snd (p ⊗ₘ p) _ : spanEnds p u v ⟶ T) t
  have hiso := isIsofibration_fibreMap_toEnds h hp t
  let s := (arrowEnd S 0).app _ (u.app _ t)
  have := quasicategory_fibre p s
  have := quasicategory_fibre p ((arrowEnd S 1).app _ (u.app _ t))
  have := quasicategory_fibre p ((arrowEnd S 1).app _ (v.app _ t))
  -- the fibre of the starts
  let sq₀ := IsPullback.of_hasPullback p (u ≫ arrowEnd S 0)
  have hπs : ((fibre (base p u v) t).ι ≫ left p u v ≫ arrowEnd X 0) ≫ p = SSet.const s := by
    rw [Category.assoc, Category.assoc, ← map_arrowEnd, left_map_assoc, ← Category.assoc,
      fibre_ι_comp, SSet.const_comp]
    rfl
  let π : (fibre (base p u v) t : SSet.{u}) ⟶ (fibre p s : SSet.{u}) :=
    Subcomplex.lift _ (range_le_fibre p s _ hπs)
  have hπ : (MorphismProperty.monomorphisms SSet.{u}).rlp π := by
    have hst : start p u v ≫ pullback.snd _ _ = base p u v := start_snd p u v
    have heq : fibreMap (start p u v) hst t ≫ (fibreIsoOfIsPullback sq₀ t).hom = π := by
      apply (cancel_mono (fibre p ((u ≫ arrowEnd S 0).app _ t)).ι).1
      rw [Category.assoc, fibreIsoOfIsPullback_hom_ι, ← Category.assoc, fibreMap_ι_comp]
      refine ((Category.assoc _ _ _).trans ?_).trans (Subcomplex.lift_ι _ _).symm
      rw [start_fst]
    exact heq ▸ MorphismProperty.comp_mem _ _ _ (rlp_fibreMap (rlp_start h hp) hst t)
      (MorphismProperty.of_isIso _ _)
  obtain ⟨σ, hσ⟩ := exists_hom_of_rlp hπ (𝟙 _)
  have hσe : IsCategoricalEquivalence_o σ :=
    IsCategoricalEquivalence_o.of_comp (isCategoricalEquivalence_of_rlp hπ)
      (by rw [hσ]; exact isCategoricalEquivalence_of_isIso _)
  -- the fibre of the ends
  have hl : ((fibre (pullback.snd (p ⊗ₘ p) _ : spanEnds p u v ⟶ T) t).ι ≫ pullback.fst _ _ ≫
      fst X X) ≫ p = SSet.const ((arrowEnd S 1).app _ (u.app _ t)) := by
    rw [Category.assoc, Category.assoc, ← tensorHom_fst p p, pullback.condition_assoc, lift_fst,
      ← Category.assoc, fibre_ι_comp, SSet.const_comp]
    rfl
  have hr : ((fibre (pullback.snd (p ⊗ₘ p) _ : spanEnds p u v ⟶ T) t).ι ≫ pullback.fst _ _ ≫
      snd X X) ≫ p = SSet.const ((arrowEnd S 1).app _ (v.app _ t)) := by
    rw [Category.assoc, Category.assoc, ← tensorHom_snd p p, pullback.condition_assoc, lift_snd,
      ← Category.assoc, fibre_ι_comp, SSet.const_comp]
    rfl
  let Φ : (fibre (pullback.snd (p ⊗ₘ p) _ : spanEnds p u v ⟶ T) t : SSet.{u}) ⟶
      (fibre p ((arrowEnd S 1).app _ (u.app _ t)) : SSet.{u}) ⊗
        fibre p ((arrowEnd S 1).app _ (v.app _ t)) :=
    lift (Subcomplex.lift _ (range_le_fibre _ _ _ hl))
      (Subcomplex.lift _ (range_le_fibre _ _ _ hr))
  let P := (fibre p ((arrowEnd S 1).app _ (u.app _ t)) : SSet.{u}) ⊗
    fibre p ((arrowEnd S 1).app _ (v.app _ t))
  let Ψ₀ : P ⟶ spanEnds p u v := pullback.lift
    ((fibre p _).ι ⊗ₘ (fibre p _).ι) (SSet.const t) (by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, Category.assoc, tensorHom_fst, tensorHom_fst_assoc, fibre_ι_comp,
          lift_fst, comp_const, SSet.const_comp]
        rfl
      · rw [Category.assoc, Category.assoc, tensorHom_snd, tensorHom_snd_assoc, fibre_ι_comp,
          lift_snd, comp_const, SSet.const_comp]
        rfl)
  let Ψ : P ⟶ (fibre (pullback.snd (p ⊗ₘ p) _ : spanEnds p u v ⟶ T) t : SSet.{u}) :=
    Subcomplex.lift Ψ₀ (range_le_fibre _ _ _ (pullback.lift_snd _ _ _))
  have hΦΨ : Φ ≫ Ψ = 𝟙 _ := by
    rw [← cancel_mono (fibre _ t).ι, Category.assoc, Subcomplex.lift_ι, Category.id_comp]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, lift_map]
      apply CartesianMonoidalCategory.hom_ext <;> simp [Subcomplex.lift_ι]
    · rw [Category.assoc, pullback.lift_snd, comp_const, fibre_ι_comp]
  have hΨΦ : Ψ ≫ Φ = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, ← cancel_mono (fibre p _).ι, Category.assoc,
        Subcomplex.lift_ι, ← Category.assoc Ψ, Subcomplex.lift_ι, pullback.lift_fst_assoc,
        tensorHom_fst, Category.id_comp]
    · rw [Category.assoc, lift_snd, ← cancel_mono (fibre p _).ι, Category.assoc,
        Subcomplex.lift_ι, ← Category.assoc Ψ, Subcomplex.lift_ι, pullback.lift_fst_assoc,
        tensorHom_snd, Category.id_comp]
  have : IsIso Φ := ⟨Ψ, hΦΨ, hΨΦ⟩
  have : Quasicategory P := quasicategory_of_iso ⟨Φ, Ψ, hΦΨ, hΨΦ⟩
  -- the functors associated to the edges
  have hσι : σ ≫ (fibre (base p u v) t).ι ≫ left p u v ≫ arrowEnd X 0 = (fibre p s).ι := by
    have := congrArg (· ≫ (fibre p s).ι) hσ
    rwa [Category.assoc, Subcomplex.lift_ι, Category.id_comp] at this
  let Ψt := fibreMap (toEnds p u v) (toEnds_base p u v) t
  have hsp := hsplit t (σ ≫ Ψt ≫ Φ ≫ fst _ _) (σ ≫ Ψt ≫ Φ ≫ snd _ _)
    (isAssociatedFunctor_of_family (σ ≫ (fibre _ t).ι ≫ left p u v)
      (fun z => isCoCartesianEdge_left p u v _) (u.app _ t)
      (by
        simp only [Category.assoc]
        rw [left_map, ← Category.assoc _ _ u, fibre_ι_comp, SSet.const_comp, comp_const])
      (arrowOf_edge _) _ (by simpa only [Category.assoc] using hσι) (by
        simp only [Φ, lift_fst, Category.assoc, Subcomplex.lift_ι]
        rw [reassoc_of% (fibreMap_ι_comp (toEnds_base p u v) t), toEnds_left]))
    (isAssociatedFunctor_of_family (σ ≫ (fibre _ t).ι ≫ right p u v)
      (fun z => isCoCartesianEdge_right p u v _) (v.app _ t)
      (by
        simp only [Category.assoc]
        rw [right_map, ← Category.assoc _ _ v, fibre_ι_comp, SSet.const_comp, comp_const])
      (arrowOf_edge _) _ (by simpa only [Category.assoc, ← left_start] using hσι) (by
        simp only [Φ, lift_snd, Category.assoc, Subcomplex.lift_ι]
        rw [reassoc_of% (fibreMap_ι_comp (toEnds_base p u v) t), toEnds_right]))
  rw [show lift (σ ≫ Ψt ≫ Φ ≫ fst _ _) (σ ≫ Ψt ≫ Φ ≫ snd _ _) = σ ≫ Ψt ≫ Φ by
    rw [← Category.assoc Ψt, ← Category.assoc σ, ← Category.assoc Ψt Φ, ← Category.assoc σ]
    exact lift_comp_fst_snd _] at hsp
  exact IsIsofibration.rlp_monomorphisms_of_isCategoricalEquivalence hiso
    ((isCategoricalEquivalence_of_isIso Φ).of_comp
      (IsCategoricalEquivalence_o.of_comp_left hσe hsp))

end edgeSpans

end InfinityCat
