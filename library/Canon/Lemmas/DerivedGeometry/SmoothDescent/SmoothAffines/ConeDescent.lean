import Canon.Lemmas.DerivedGeometry.SmoothDescent.SmoothAffines.HomotopyLift
import Canon.Lemmas.DerivedGeometry.SmoothDescent.LabelledBaseChange
import Canon.Lemmas.InfinityCat.EdgeSubcomplexHomotopy
import Canon.Lemmas.InfinityCat.MarkedDescent.NerveValues
import Canon.Lemmas.InfinityCat.PairingRestriction
import Canon.Lemmas.InfinityCat.PullbackCoproductInitial

/-!
# Descent along a cone of coproducts with the initial tuples

Let `κ` be a cone whose base consists of coproducts of the apex `z` with the images of initial
labelled tuples of `f`.  In the slice under `z` the base is then a diagram of initial tuples of the
pullback of `f`.  So if sections descend to the image of this pullback, then they descend along
the base of `κ`.

## Main results

* `DerivedGeometry.isStronglyInitial_lifted_value`: the tuples over the base are initial.
* `DerivedGeometry.descends_base_of_coproductCone`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open InfinityCat.MarkedPair (Descends)
open InfinityCat.MappingFamily (family toBase toFamily)
open Limits (pullback pushout)
open SSet (edgeClass)

noncomputable section

namespace DerivedGeometry

variable {U K K' : SSet.{u}} [Quasicategory K] [Quasicategory K'] {I : Type u} [SmallCategory I]
  {e : I ⥤ SimplexCategory} {Λ : Type u} {c : ∀ n, U.obj n → Λ}
  (hc : ∀ {n m : SimplexCategoryᵒᵖ} (φ : n ⟶ m) (x : U.obj n), c m (U.map φ x) = c n x)

omit [Quasicategory K] [Quasicategory K'] in
/-- A tuple of the pullback is determined by its tuple and its image, and every pair occurs. -/
theorem exists_isIso_toPullback (f : U ⟶ K) (g : K' ⟶ K) (j : LabelledIndex e Λ) :
    ∃ M : ((labelledTuples e (toBase f g) (familyLabel c f g) (fun φ w => hc φ w.1.1)).obj
        (op j)) ⟶ pullback (labelledPartImage hc f j) g,
      IsIso M ∧ M ≫ Limits.pullback.fst _ _ = (labelledBaseChange hc f g).app (op j) ∧
        M ≫ Limits.pullback.snd _ _ = (labelledTuplesImage e (toBase f g) (familyLabel c f g)
          (fun φ w => hc φ w.1.1)).app (op j) := by
  let M := Limits.pullback.lift (f := labelledPartImage hc f j) (g := g)
    ((labelledBaseChange hc f g).app (op j))
    ((labelledTuplesImage e (toBase f g) (familyLabel c f g) (fun φ w => hc φ w.1.1)).app (op j)) rfl
  have h₁ : M ≫ Limits.pullback.fst _ _ = (labelledBaseChange hc f g).app (op j) :=
    Limits.pullback.lift_fst _ _ _
  have h₂ : M ≫ Limits.pullback.snd _ _ = (labelledTuplesImage e (toBase f g) (familyLabel c f g)
      (fun φ w => hc φ w.1.1)).app (op j) := Limits.pullback.lift_snd _ _ _
  have : ∀ n, IsIso (M.app n) := fun n => (isIso_iff_bijective _).2 ⟨fun x y h => ?_, fun w => ?_⟩
  · exact ⟨M, NatIso.isIso_of_isIso_app _, h₁, h₂⟩
  · refine Subtype.ext (fibrePowerBaseChange_injective f g _ n x.1 y.1 ?_ ?_)
    · exact congrArg Subtype.val ((ConcreteCategory.congr_hom (NatTrans.congr_app h₁ n) x).symm.trans
        ((congrArg ((Limits.pullback.fst (labelledPartImage hc f j) g).app n) h).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ n) y)))
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app h₂ n) x).symm.trans
        ((congrArg ((Limits.pullback.snd (labelledPartImage hc f j) g).app n) h).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app h₂ n) y))
  · let x := (Limits.pullback.fst (labelledPartImage hc f j) g).app n w
    let y := (Limits.pullback.snd (labelledPartImage hc f j) g).app n w
    have hxy : (labelledPartImage hc f j).app n x = g.app n y :=
      ConcreteCategory.congr_hom (NatTrans.congr_app
        (Limits.pullback.condition (f := labelledPartImage hc f j) (g := g)) n) w
    obtain ⟨a, ha, ha'⟩ := exists_fibrePowerBaseChange_eq f g _ n x.1 y hxy
    refine ⟨⟨a, fun b => (congrArg (fun q => c n (q.1.2 b)) ha).trans (x.2 b)⟩, ?_⟩
    refine InfinityCat.pullback_app_ext (n := n.unop.len) ?_ ?_
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ n) _).trans (Subtype.ext ha)
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app h₂ n) _).trans ha'

variable {f : U ⟶ K} {g : K' ⟶ K}

/-- **The lifted tuples are strongly initial**: their classes from an initial tuple and from an
initial vertex of the new base have as images a coproduct. -/
theorem isStronglyInitial_lifted_value (hg : leftFibrations g) {j : LabelledIndex e Λ}
    (hj : leftFibrations (labelledPartImage hc f j))
    (hex : ∃ t : ((labelledTuples e (toBase f g) (familyLabel c f g)
      (fun φ w => hc φ w.1.1)).obj (op j)) _⦋0⦌, IsStronglyInitial t)
    {x : (labelledPart e f c hc j : SSet.{u}) _⦋0⦌} (hx : IsStronglyInitial x)
    {z : K' _⦋0⦌} (hz : IsStronglyInitial z)
    (t : ((labelledTuples e (toBase f g) (familyLabel c f g)
      (fun φ w => hc φ w.1.1)).obj (op j)) _⦋0⦌)
    (E : Edge x (((labelledBaseChange hc f g).app (op j)).app _ t))
    (l : Edge z (((labelledTuplesImage e (toBase f g) (familyLabel c f g)
      (fun φ w => hc φ w.1.1)).app (op j)).app _ t))
    {a b m : K _⦋0⦌} (ea : Edge a m) (eb : Edge b m)
    (ha : (labelledPartImage hc f j).app _ E.edge = ea.edge)
    (hb : g.app _ l.edge = eb.edge)
    (hcop : ∀ (w : K _⦋0⦌) (p₁ : hoObj a ⟶ hoObj w) (p₂ : hoObj b ⟶ hoObj w),
      ∃! s, edgeClass ea ≫ s = p₁ ∧ edgeClass eb ≫ s = p₂) :
    IsStronglyInitial t := by
  obtain ⟨M, hM, hM₁, hM₂⟩ := exists_isIso_toPullback hc f g j
  have := hM
  have := hj.innerFibration
  have : Quasicategory (labelledPart e f c hc j : SSet.{u}) :=
    quasicategory_of_innerFibration (labelledPartImage hc f j)
  obtain ⟨t₀, ht₀⟩ := hex
  let w := M.app _ t
  let e₁ : Edge x ((Limits.pullback.fst (labelledPartImage hc f j) g).app _ w) :=
    E.ofEq rfl (ConcreteCategory.congr_hom (NatTrans.congr_app hM₁ (op ⦋0⦌)) t).symm
  let e₂ : Edge z ((Limits.pullback.snd (labelledPartImage hc f j) g).app _ w) :=
    l.ofEq rfl (ConcreteCategory.congr_hom (NatTrans.congr_app hM₂ (op ⦋0⦌)) t).symm
  let e₂' := (e₂.map g).ofEq rfl (snd_app_pullback w)
  refine (isStronglyInitial_app_iff_of_isIso M t).1 (isStronglyInitial_pullback_of_existsUnique hj hg
    hx hz ⟨M.app _ t₀, (isStronglyInitial_app_iff_of_isIso M t₀).2 ht₀⟩ (edgeClass e₁)
    (edgeClass e₂) fun w' p₁ p₂ => ?_)
  have h := existsUnique_of_edge_eq ea eb (e₁.map (labelledPartImage hc f j)) e₂' ha.symm hb.symm
    hcop w' p₁ p₂
  exact (existsUnique_congr fun s => and_congr Iff.rfl (iff_of_eq (congrArg (fun q => q ≫ s = p₂)
    (InfinityCat.edgeClass_ofEq_tgt (e₂.map g) (snd_app_pullback w))))).1 h

omit [Quasicategory K] [Quasicategory K'] in
/-- Tuples and their images over the new base give tuples of the pullback. -/
theorem exists_lift_pullbackTuples {C : SSet.{u}}
    (ψ : C ⟶ relativeContravariantNerve (labelledTuples e f c hc)) (l : C ⟶ K')
    (h : ψ ≫ relativeContravariantNerve.desc (labelledTuplesImage e f c hc) = l ≫ g) :
    ∃ φ : C ⟶ relativeContravariantNerve
        (labelledTuples e (toBase f g) (familyLabel c f g) (fun θ w => hc θ w.1.1)),
      φ ≫ relativeContravariantNerve.map (𝟭 _) (labelledBaseChange hc f g) = ψ ∧
        φ ≫ relativeContravariantNerve.desc
          (labelledTuplesImage e (toBase f g) (familyLabel c f g) (fun θ w => hc θ w.1.1)) = l ∧
        φ ≫ relativeContravariantNerve.proj _ = ψ ≫ relativeContravariantNerve.proj _ := by
  let ε := labelledTuplesImage e f c hc
  let ε' := labelledTuplesImage e (toBase f g) (familyLabel c f g) (fun θ w => hc θ w.1.1)
  let α := labelledBaseChange (e := e) hc f g
  have hα : ∀ i, α.app i ≫ ε.app i = ε'.app i ≫ g := fun i => by
    ext n x
    rfl
  obtain ⟨m, hm, hm₁, hm₂⟩ := relativeContravariantNerve.exists_isIso_family g α hα
    (fun i n x y h h' => Subtype.ext (fibrePowerBaseChange_injective f g _ n x.1 y.1
      (congrArg Subtype.val h) h'))
    (fun i n x y h => by
      obtain ⟨a, ha, ha'⟩ := exists_fibrePowerBaseChange_eq f g _ n x.1 y h
      exact ⟨⟨a, fun b => (congrArg (fun w => c n (w.1.2 b)) ha).trans (x.2 b)⟩,
        Subtype.ext ha, ha'⟩)
  let s : C ⟶ (family (relativeContravariantNerve.desc ε) g : SSet.{u}) :=
    Subcomplex.lift (lift ψ l) (MappingFamily.range_lift_le_family _ _ h)
  have hs₁ : s ≫ toFamily (relativeContravariantNerve.desc ε) g = ψ := rfl
  have hs₂ : s ≫ toBase (relativeContravariantNerve.desc ε) g = l := rfl
  have h₁ : (s ≫ inv m) ≫ relativeContravariantNerve.map (Q := labelledTuples e f c hc) (𝟭 _) α = ψ := by
    rw [← hm₁, Category.assoc, IsIso.inv_hom_id_assoc, hs₁]
  refine ⟨s ≫ inv m, h₁, ?_, ?_⟩
  · rw [← hm₂, Category.assoc, IsIso.inv_hom_id_assoc, hs₂]
  · conv_rhs => rw [← h₁]
    rfl

omit [Quasicategory K] [Quasicategory K'] in
/-- The edge of a lifted homotopy at a vertex, between the values of tuples. -/
theorem exists_edge_lifted_value
    {φ : nerve (LabelledIndex e Λ) ⟶ relativeContravariantNerve (labelledTuples e f c hc)}
    (hφ : φ ≫ relativeContravariantNerve.proj _ = 𝟙 _)
    (hφv : ∀ j, ∃ x, IsStronglyInitial x ∧ φ.app (op ⦋0⦌) (nerveEquiv.symm j) =
      (relativeContravariantNerve.inclusion (labelledTuples e f c hc) j).app _ x)
    {δ : nerve (LabelledIndex e Λ) ⊗ Δ[1] ⟶ K}
    {G : nerve (LabelledIndex e Λ) ⊗ Δ[1] ⟶
      relativeContravariantNerve (labelledTuples e f c hc)}
    (hG₀ : ι₀ ≫ G = φ)
    (hG : G ≫ relativeContravariantNerve.desc (labelledTuplesImage e f c hc) = δ)
    (hGp : G ≫ relativeContravariantNerve.proj _ =
      fst _ _ ≫ φ ≫ relativeContravariantNerve.proj _)
    {φ' : nerve (LabelledIndex e Λ) ⟶ relativeContravariantNerve
      (labelledTuples e (toBase f g) (familyLabel c f g) (fun θ w => hc θ w.1.1))}
    (hφ'map : φ' ≫ relativeContravariantNerve.map (𝟭 _) (labelledBaseChange hc f g) = ι₁ ≫ G)
    (j : LabelledIndex e Λ)
    (t' : ContravariantNerveSimplex
      (labelledTuples e (toBase f g) (familyLabel c f g) (fun θ w => hc θ w.1.1)) ⦋0⦌)
    (ht' : t' = φ'.app (op ⦋0⦌) (nerveEquiv.symm j)) (h : t'.chain.obj 0 = j) :
    ∃ (x : (labelledPart e f c hc j : SSet.{u}) _⦋0⦌) (E : Edge x
        (((labelledBaseChange hc f g).app (op j)).app _
          (relativeContravariantNerve.firstValue t' h))),
      IsStronglyInitial x ∧ (labelledPartImage hc f j).app _ E.edge =
        δ.app _ (((nerve (LabelledIndex e Λ)).σ 0 (nerveEquiv.symm j),
          SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) :
            (nerve (LabelledIndex e Λ) ⊗ Δ[1]) _⦋1⦌) := by
  let C := nerve (LabelledIndex e Λ)
  let a : C _⦋0⦌ := nerveEquiv.symm j
  subst ht'
  -- the edge of the lifted homotopy at the vertex
  let w₁ : (C ⊗ Δ[1]) _⦋1⦌ := (C.σ 0 a, SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))
  let σ : ContravariantNerveSimplex (labelledTuples e f c hc) ⦋1⦌ := G.app _ w₁
  have hσ : σ.chain = (Functor.const _).obj j := by
    have h₁ : σ.chain = C.σ 0 a :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app hGp (op ⦋1⦌)) w₁).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app hφ (op ⦋1⦌)) (C.σ 0 a))
    rw [h₁]
    exact CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ =>
      ((Category.id_comp _).trans (Category.comp_id _)).symm
  let t₀ : ContravariantNerveSimplex (labelledTuples e f c hc) ⦋0⦌ := φ.app _ a
  let t₁ : ContravariantNerveSimplex (labelledTuples e f c hc) ⦋0⦌ :=
    (relativeContravariantNerve.map (𝟭 _) (labelledBaseChange hc f g)).app _ (φ'.app _ a)
  have ht₀ : t₀ = (relativeContravariantNerve (labelledTuples e f c hc)).map
      (SimplexCategory.δ 1).op σ := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hG₀ (op ⦋0⦌)) a).symm.trans ?_
    refine Eq.trans ?_ (NatTrans.naturality_apply G (SimplexCategory.δ (1 : Fin 2)).op w₁)
    exact congrArg (G.app _) (Prod.ext (SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) a).symm
      (stdSimplex.objEquiv.injective (by ext (i : Fin 1); fin_cases i; rfl)))
  have ht₁ : t₁ = (relativeContravariantNerve (labelledTuples e f c hc)).map
      (SimplexCategory.δ 0).op σ := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hφ'map (op ⦋0⦌)) a).trans ?_
    refine Eq.trans ?_ (NatTrans.naturality_apply G (SimplexCategory.δ (0 : Fin 2)).op w₁)
    exact congrArg (G.app _) (Prod.ext (SSet.δ_comp_σ_self_apply (i := (0 : Fin 1)) a).symm
      (stdSimplex.objEquiv.injective (by ext (i : Fin 1); fin_cases i; rfl)))
  obtain ⟨x, hx, hxa⟩ := hφv j
  have hta₀ : (φ ≫ relativeContravariantNerve.proj _).app (op ⦋0⦌) a = a := by
    rw [hφ]
    rfl
  have h₀ : t₀.chain.obj 0 = j := congrArg (fun ch : ComposableArrows _ 0 => ch.obj 0) hta₀
  obtain ⟨E, hE⟩ := relativeContravariantNerve.exists_edge_value (labelledTuplesImage e f c hc) σ
    hσ t₀ t₁ ht₀ ht₁ h₀ h
  refine ⟨relativeContravariantNerve.firstValue t₀ h₀, ?_, ?_, ?_⟩
  · exact E.ofEq rfl
      (relativeContravariantNerve.app_firstValue_map (labelledBaseChange hc f g) _ h).symm
  · exact relativeContravariantNerve.isStronglyInitial_firstValue_inclusion j hx t₀ hxa h₀
  · refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app hG (op ⦋1⦌)) w₁)
    exact hE

variable {X S : SSet.{u}} {q : X ⟶ S} [Quasicategory S] {D : I ⥤ I} {η : 𝟭 I ⟶ D} {i₀ : I}
  {η₀ : (Functor.const I).obj i₀ ⟶ D} {τ : D ⋙ e ⟶ e ⋙ shiftSimplex}

omit [Quasicategory K'] in
/-- **Descent along a cone of coproducts with the initial tuples.** -/
theorem descends_base_of_coproductCone (hq : IsCoCartesianFibration q) (v : K ⟶ S)
    (hf : leftFibrations f) (hi₀ : e.obj i₀ = ⦋0⦌)
    (hη : ∀ i, e.map (η.app i) ≫ τ.app i = shiftSimplexSucc.app (e.obj i))
    (hη₀ : ∀ i a, (e.map (η₀.app i) ≫ τ.app i).toOrderHom a = 0)
    (hparts : ∀ j, leftFibrations (labelledPartImage (e := e) hc f j))
    {φ : nerve (LabelledIndex e Λ) ⟶ relativeContravariantNerve (labelledTuples e f c hc)}
    (hφ : φ ≫ relativeContravariantNerve.proj _ = 𝟙 _)
    (hφv : ∀ j, ∃ x, IsStronglyInitial x ∧ φ.app (op ⦋0⦌) (nerveEquiv.symm j) =
      (relativeContravariantNerve.inclusion (labelledTuples e f c hc) j).app _ x)
    (κ : cylinderCone (nerve (LabelledIndex e Λ)) ⟶ K)
    (z : K _⦋0⦌) (hz : κ.app _ (cylinderCone.apex (nerve (LabelledIndex e Λ))) = z)
    (hlocal : Descends q (altSlice.forget (SSet.const z : Δ[0] ⟶ K) ≫ v)
      (InfinityCat.fullSubcomplex _ (imageVertices
        (toBase f (altSlice.forget (SSet.const z : Δ[0] ⟶ K))))).ι)
    (hex : ∀ j, ∃ t : ((labelledTuples e (toBase f (altSlice.forget (SSet.const z : Δ[0] ⟶ K)))
      (familyLabel c f (altSlice.forget (SSet.const z : Δ[0] ⟶ K)))
      (fun φ w => hc φ w.1.1)).obj (op j)) _⦋0⦌, IsStronglyInitial t)
    (δ : nerve (LabelledIndex e Λ) ⊗ Δ[1] ⟶ K)
    (δ₀ : ι₀ ≫ δ = φ ≫ relativeContravariantNerve.desc (labelledTuplesImage e f c hc))
    (δ₁ : ι₁ ≫ δ = cylinderCone.base _ ≫ κ)
    (hcop : ∀ (a : (nerve (LabelledIndex e Λ)) _⦋0⦌) (w : K _⦋0⦌)
      (p₁ : hoObj ((ι₀ ≫ pushout.inr _ _ ≫ κ).app _ a) ⟶ hoObj w)
      (p₂ : hoObj ((φ ≫ relativeContravariantNerve.desc
        (labelledTuplesImage e f c hc)).app _ a) ⟶ hoObj w),
      ∃! s : hoObj ((cylinderCone.base _ ≫ κ).app _ a) ⟶ hoObj w,
        edgeClass (MapEdge.component (pushout.inr _ _ ≫ κ) rfl (Category.assoc _ _ _).symm a) ≫ s =
            p₁ ∧
          edgeClass (MapEdge.component δ δ₀ δ₁ a) ≫ s = p₂) :
    Descends q (κ ≫ v) (cylinderCone.base (nerve (LabelledIndex e Λ))) := by
  let C := nerve (LabelledIndex e Λ)
  let fz := altSlice.forget (SSet.const z : Δ[0] ⟶ K)
  have hfz : leftFibrations fz := altSlice.leftFibrations_forget _
  have := hfz.innerFibration
  have : Quasicategory (altSlice (SSet.const z : Δ[0] ⟶ K)) := quasicategory_of_innerFibration fz
  let c₀ := altSlice.coconeVertexOf (p := (SSet.const z : Δ[0] ⟶ K)) (SSet.const z) z
    (comp_const _ _) (comp_const _ _)
  have hc₀ : IsStronglyInitial c₀ := HomInitial.isStronglyInitial_identity z
  -- the cone lifts to the slice under its apex
  have sq : CommSq (SSet.yonedaEquiv.symm c₀)
      (SSet.const (cylinderCone.apex C) : Δ[0] ⟶ cylinderCone C) fz κ := ⟨by
    rw [SSet.yonedaEquiv_symm_comp, SSet.const_comp, hz]
    refine SSet.yonedaEquiv.injective ?_
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
    exact SSet.yonedaEquiv_const z⟩
  have := cylinderCone.leftAnodyne_const_apex C fz hfz
  obtain ⟨ℓ, hℓ₀, hℓ⟩ : ∃ ℓ, (SSet.const (cylinderCone.apex C) : Δ[0] ⟶ cylinderCone C) ≫ ℓ =
      SSet.yonedaEquiv.symm c₀ ∧ ℓ ≫ fz = κ := ⟨sq.lift, sq.fac_left, sq.fac_right⟩
  have hℓd : Descends q (fz ≫ v) ℓ := by
    have : Mono (SSet.const (cylinderCone.apex C) : Δ[0] ⟶ cylinderCone C) :=
      SSet.stdSimplex.isTerminalObj₀.mono_from _
    have : Mono (SSet.yonedaEquiv.symm c₀) := SSet.stdSimplex.isTerminalObj₀.mono_from _
    have h₁ := MarkedPair.descends_of_leftAnodyne hq (cylinderCone.leftAnodyne_const_apex C)
      (ℓ ≫ fz ≫ v)
    have h₂ := MarkedPair.descends_of_leftAnodyne hq hc₀.leftAnodyne (fz ≫ v)
    rw [← hℓ₀] at h₂
    exact MarkedPair.Descends.of_comp_right h₁ h₂
  suffices hl : Descends q (fz ≫ v) (cylinderCone.base C ≫ ℓ) by
    have h := MarkedPair.Descends.of_comp_left hℓd hl
    rwa [← Category.assoc, hℓ] at h
  -- the base as tuples of the pullback
  obtain ⟨G, hG₀, hG, hGp⟩ := exists_labelledTuples_homotopy_lift e hc hf φ δ δ₀
  let ψ : C ⟶ relativeContravariantNerve (labelledTuples e f c hc) := ι₁ ≫ G
  have hψ : ψ ≫ relativeContravariantNerve.desc (labelledTuplesImage e f c hc) =
      (cylinderCone.base C ≫ ℓ) ≫ fz := by
    refine (Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) hG).trans (δ₁.trans ?_))
    exact ((Category.assoc _ _ _).trans (congrArg (cylinderCone.base C ≫ ·) hℓ)).symm
  let P' := labelledTuples e (toBase f fz) (familyLabel c f fz) (fun φ w => hc φ w.1.1)
  let ε' := labelledTuplesImage e (toBase f fz) (familyLabel c f fz) (fun φ w => hc φ w.1.1)
  obtain ⟨φ', hφ'map, hφ'desc, hφ'ψ⟩ :=
    exists_lift_pullbackTuples hc ψ (cylinderCone.base C ≫ ℓ) hψ
  have hφ'proj : φ' ≫ relativeContravariantNerve.proj P' = 𝟙 _ := by
    rw [hφ'ψ, Category.assoc, hGp, ι₁_fst_assoc, hφ]
  refine hφ'desc ▸ (descends_image_iff_of_section (D := D) (η := η) (η₀ := η₀) (τ := τ) e
    (toBase f fz) (familyLabel c f fz) (fun φ w => hc φ w.1.1) hq (fz ≫ v)
    (leftFibrations_toBase hf fz) hi₀ hη hη₀ hφ'proj fun a => ?_).1 hlocal
  obtain ⟨j, rfl⟩ := nerveEquiv.symm.surjective a
  let a : C _⦋0⦌ := nerveEquiv.symm j
  let t' : ContravariantNerveSimplex P' ⦋0⦌ := φ'.app _ a
  refine relativeContravariantNerve.isInitialOver_proj _ fun {j'} h => ?_
  have hta : (φ' ≫ relativeContravariantNerve.proj P').app (op ⦋0⦌) a = a := by
    rw [hφ'proj]
    rfl
  have hchain : t'.chain.obj 0 = j := congrArg (fun ch : ComposableArrows _ 0 => ch.obj 0) hta
  obtain rfl : j = j' := hchain.symm.trans h
  obtain ⟨x, E, hx, hE⟩ :=
    exists_edge_lifted_value hc hφ hφv hG₀ hG hGp hφ'map j t' rfl h
  let val := relativeContravariantNerve.firstValue t' h
  let lc := MapEdge.component (pushout.inr _ _ ≫ ℓ) rfl rfl a
  have hls : (ι₀ ≫ pushout.inr _ _ ≫ ℓ).app _ a = c₀ := by
    rw [← reassoc_of% (pushout.condition (f := stdSimplex.isTerminalObj₀.from C) (g := ι₀)),
      ← cylinderCone.const_apex, hℓ₀]
    rw [show SSet.yonedaEquiv.symm c₀ = SSet.const c₀ from SSet.yonedaEquiv.injective
      ((Equiv.apply_symm_apply _ _).trans (SSet.yonedaEquiv_const c₀).symm), SSet.comp_const]
    exact SSet.const_app_vertex c₀ a
  have hlt : (ι₁ ≫ pushout.inr _ _ ≫ ℓ).app _ a = (ε'.app (op j)).app _ val := by
    rw [relativeContravariantNerve.desc_firstValue ε' t' h, ← Category.assoc]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hφ'desc (op ⦋0⦌)) a).symm
  refine isStronglyInitial_lifted_value hc hfz (hparts j) (hex j)
    hx hc₀ val E
    (lc.ofEq hls hlt) (MapEdge.component δ δ₀ δ₁ a)
    (MapEdge.component (pushout.inr _ _ ≫ κ) rfl (Category.assoc _ _ _).symm a) ?_ ?_
    fun w p₁ p₂ => (existsUnique_congr fun _ => and_comm).1 (hcop a w p₂ p₁)
  · rw [MapEdge.component_edge]
    exact hE
  · change fz.app _ lc.edge = _
    rw [MapEdge.component_edge, MapEdge.component_edge]
    exact congrArg (fun F : cylinderCone C ⟶ K =>
      ((pushout.inr _ _ : C ⊗ Δ[1] ⟶ cylinderCone C) ≫ F).app (op ⦋1⦌)
        ((C.σ 0 a, SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) : (C ⊗ Δ[1]) _⦋1⦌)) hℓ

end DerivedGeometry

end
