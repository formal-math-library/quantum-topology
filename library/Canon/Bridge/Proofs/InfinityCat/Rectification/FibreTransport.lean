import Canon.Bridge.Proofs.InfinityCat.Powers.Fibrations
import Canon.Lemmas.InfinityCat.CoCartesianTransportRel

/-!
# Uniqueness of transport between the fibres of a coCartesian fibration

Two coCartesian transformations over an arrow of the base with the same start have naturally
equivalent ends in the fibre over its target.

## Main results

* `InfinityCat.isPullback_fibre_toPoint`
* `InfinityCat.IsCoCartesianFibration.areNaturallyEquivalent_of_transformations`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {D : Type u} [Category.{0} D] {X : SSet.{u}} {p : X ⟶ nerve D}

/-- A simplicial set has one map to the nerve of the point. -/
def toNervePoint (K : SSet.{u}) : K ⟶ nerve (DeltaN.{u} 0) where
  app _ := ↾fun _ => (Functor.const _).obj (DeltaN.of fun k => k.elim0)
  naturality _ _ _ := rfl

/-- The nerve of the point has one simplex in each degree. -/
instance (Δ : SimplexCategoryᵒᵖ) : Subsingleton ((nerve (DeltaN.{u} 0)).obj Δ) :=
  ⟨fun _ _ => CategoryTheory.Functor.ext (fun _ => ULift.ext _ _ (funext fun k => k.elim0))
    fun _ _ _ => funext fun k => k.elim0⟩

/-- The fibre over a vertex is a pullback along it. -/
theorem isPullback_fibre_toPoint {S : SSet.{u}} (q : X ⟶ S) (s : S _⦋0⦌) :
    IsPullback (fibre q s).ι (toNervePoint _) q (SSet.const s) := by
  let e : (Subcomplex.ofSimplex s : SSet.{u}) ≅ nerve (DeltaN.{u} 0) :=
    { hom := toNervePoint _
      inv := Subcomplex.lift (SSet.const s) (by
        rintro Δ _ ⟨_, rfl⟩
        exact ⟨(SimplexCategory.isTerminalZero.from _).op, rfl⟩)
      hom_inv_id := NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun x =>
        Subtype.ext (eq_of_mem_ofSimplex_vertex s (Subtype.prop _) x.2))
      inv_hom_id := NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun x =>
        Subsingleton.elim _ _) }
  refine (SSet.isPullback_fromPreimage q (Subcomplex.ofSimplex s)).of_iso
    (Iso.refl _) (Iso.refl _) e (Iso.refl _) ?_ ?_ ?_ ?_
  · simp [fibre]
  · exact NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun x =>
      Subsingleton.elim _ _)
  · simp
  · exact NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun x =>
      eq_of_mem_ofSimplex_vertex s x.2 ⟨(SimplexCategory.isTerminalZero.from _).op, rfl⟩)

/-- An edge of a fibre which is coCartesian in the total space is invertible in the fibre. -/
theorem IsCoCartesianFibration.isInvertibleEdge_fibre (hp : IsCoCartesianFibration p)
    {s : (nerve D) _⦋0⦌} (e : (fibre p s : SSet.{u}) _⦋1⦌) (he : IsCoCartesianEdge p e.1) :
    IsInvertibleEdge (Edge.mk' e) := by
  have sq := isPullback_fibre_toPoint p s
  have hF : IsCoCartesianFibration (toNervePoint (fibre p s : SSet.{u})) := .of_isPullback sq hp
  have := hF.1
  have : Quasicategory (fibre p s : SSet.{u}) := quasicategory_of_innerFibration (toNervePoint _)
  rw [isInvertibleEdge_iff_isEquivalenceEdge]
  have hv : IsCoCartesianEdge (toNervePoint (fibre p s : SSet.{u})) e := .of_isPullback sq he
  let c : (nerve (DeltaN.{u} 0)) _⦋0⦌ := (Functor.const _).obj (DeltaN.of fun k => k.elim0)
  exact hv.isEquivalenceEdge_of_degenerate hF.1 (s := c) (Subsingleton.elim _ _)

/-- A map of two variables on the simplices with constant second coordinate, from its values at
both. -/
def glueEnds {K T : SSet.{u}} (G G' : K ⊗ Δ[1] ⟶ T) :
    (((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).preimage (snd K Δ[1]) :
      (K ⊗ Δ[1]).Subcomplex) : SSet.{u}) ⊗ Δ[1] ⟶ T where
  app Δ := ↾fun z => if stdSimplex.asOrderHom z.1.1.2 0 = 0
    then G.app Δ ((z.1.1.1, z.2) : (K ⊗ Δ[1] : SSet.{u}).obj Δ)
    else G'.app Δ ((z.1.1.1, z.2) : (K ⊗ Δ[1] : SSet.{u}).obj Δ)
  naturality Δ Δ' f := ConcreteCategory.hom_ext _ _ fun ⟨⟨⟨x, b⟩, hb⟩, c⟩ => by
    have hconst : ∀ i, stdSimplex.asOrderHom b i = stdSimplex.asOrderHom b 0 := by
      intro i
      have hb' : ¬ Function.Surjective (stdSimplex.asOrderHom b) := hb
      revert hb'
      have h0 : stdSimplex.asOrderHom b 0 ≤ stdSimplex.asOrderHom b i :=
        (stdSimplex.asOrderHom b).monotone (Fin.zero_le i)
      by_contra h
      simp only [Classical.not_imp] at h
      refine h.1 fun y => ?_
      rcases lt_or_eq_of_le h0 with h' | h'
      · fin_cases y
        · exact ⟨0, Fin.ext (by simp only [Fin.lt_def] at h'; simp; omega)⟩
        · exact ⟨i, Fin.ext (by simp only [Fin.lt_def] at h'; simp; omega)⟩
      · exact absurd h'.symm h.2
    have h0 : stdSimplex.asOrderHom ((Δ[1] : SSet.{u}).map f b) 0 = stdSimplex.asOrderHom b 0 :=
      hconst _
    let z : (K ⊗ Δ[1] : SSet.{u}).obj Δ := (x, c)
    show (if stdSimplex.asOrderHom ((Δ[1] : SSet.{u}).map f b) 0 = 0
        then G.app Δ' ((K ⊗ Δ[1] : SSet.{u}).map f z)
        else G'.app Δ' ((K ⊗ Δ[1] : SSet.{u}).map f z)) =
      T.map f (if stdSimplex.asOrderHom b 0 = 0 then G.app Δ z else G'.app Δ z)
    rw [h0]
    split
    · exact NatTrans.naturality_apply G f z
    · exact NatTrans.naturality_apply G' f z

/-- CoCartesian transformations over an arrow with the same start have naturally equivalent
ends. -/
theorem IsCoCartesianFibration.areNaturallyEquivalent_of_transformations
    (hp : IsCoCartesianFibration p) {K : SSet.{u}} {f : (nerve D) _⦋1⦌} {s : (nerve D) _⦋0⦌}
    (hs : (nerve D).δ 0 f = s) {G G' : K ⊗ Δ[1] ⟶ X}
    (hG : IsCoCartesianTransformation p f G) (hG' : IsCoCartesianTransformation p f G')
    (h₀ : ι₀ ≫ G = ι₀ ≫ G') {F F' : K ⟶ (fibre p s : SSet.{u})}
    (hF : ι₁ ≫ G = F ≫ (fibre p s).ι) (hF' : ι₁ ≫ G' = F' ≫ (fibre p s).ι) :
    AreNaturallyEquivalent F F' := by
  let A := ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).preimage (snd K Δ[1]) :
    (K ⊗ Δ[1]).Subcomplex)
  let H : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ nerve D := snd _ _ ≫ SSet.yonedaEquiv.symm f
  have hglue : ∀ (Δ) (z : ((A : SSet.{u}) ⊗ Δ[1]).obj Δ),
      (glueEnds G G').app Δ z = if stdSimplex.asOrderHom z.1.1.2 0 = 0
        then G.app Δ ((z.1.1.1, z.2) : (K ⊗ Δ[1] : SSet.{u}).obj Δ)
        else G'.app Δ ((z.1.1.1, z.2) : (K ⊗ Δ[1] : SSet.{u}).obj Δ) := fun _ _ => rfl
  obtain ⟨L, hLp, hLA, hL₀, hLc⟩ := hp.exists_coCartesian_homotopy_of_mono A.ι
    (fst _ _ ≫ ι₀ ≫ G) H (glueEnds G G')
    (by
      rw [Category.assoc, Category.assoc, hG.1, ← Category.assoc (ι₀ : K ⟶ _), ι₀_snd,
        ← Category.assoc, ι₀_snd]
      rfl)
    (NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun z => by
      show p.app Δ ((glueEnds G G').app Δ z) = H.app Δ ((A.ι ▷ Δ[1]).app Δ z)
      rw [hglue]
      split
      · exact ConcreteCategory.congr_hom (NatTrans.congr_app hG.1 Δ)
          ((z.1.1.1, z.2) : (K ⊗ Δ[1] : SSet.{u}).obj Δ)
      · exact ConcreteCategory.congr_hom (NatTrans.congr_app hG'.1 Δ)
          ((z.1.1.1, z.2) : (K ⊗ Δ[1] : SSet.{u}).obj Δ)))
    (NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun z => by
      show (glueEnds G G').app Δ ((ι₀ : (A : SSet.{u}) ⟶ _).app Δ z) = (ι₀ ≫ G).app Δ z.1.1
      rw [hglue]
      split
      · rfl
      · exact (ConcreteCategory.congr_hom (NatTrans.congr_app h₀ Δ) z.1.1).symm))
    (fun k => by
      show IsCoCartesianEdge p ((glueEnds G G').app _ _)
      rw [hglue]
      split
      · exact hG.2 k.1.1
      · exact hG'.2 k.1.1)
  have hE : (ι₁ ≫ L) ≫ p = SSet.const s := by
    rw [Category.assoc, hLp, ← Category.assoc, ι₁_snd, const_comp, yonedaEquiv_symm_app_one, hs]
  let E : K ⊗ Δ[1] ⟶ (fibre p s : SSet.{u}) :=
    Subcomplex.lift (ι₁ ≫ L) (range_le_fibre p s _ hE)
  have hL : ∀ (Δ) (z : (A : SSet.{u}).obj Δ) (c : (Δ[1] : SSet.{u}).obj Δ),
      L.app Δ ((z.1, c) : ((K ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u}).obj Δ) =
        (glueEnds G G').app Δ ((z, c) : ((A : SSet.{u}) ⊗ Δ[1]).obj Δ) := fun Δ z c =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hLA Δ) ((z, c) : ((A : SSet.{u}) ⊗ Δ[1]).obj Δ)
  have mem : ∀ (c : Fin 2) (Δ) (x : K.obj Δ),
      (x, (SSet.const (stdSimplex.obj₀Equiv.symm c) : K ⟶ Δ[1]).app Δ x) ∈ A.obj Δ := by
    intro c Δ x hsurj
    obtain ⟨a, ha⟩ := hsurj (if c = 0 then 1 else 0)
    replace ha : c = if c = 0 then 1 else 0 := ha
    fin_cases c <;> simp at ha
  refine ⟨E, ?_, ?_, fun k => hp.isInvertibleEdge_fibre _ ?_⟩
  · refine (cancel_mono (fibre p s).ι).1 ?_
    rw [Category.assoc, Subcomplex.lift_ι, ← hF]
    refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun x => ?_)
    refine (hL Δ ⟨_, mem 0 Δ x⟩ _).trans ((hglue Δ _).trans ?_)
    exact if_pos rfl
  · refine (cancel_mono (fibre p s).ι).1 ?_
    rw [Category.assoc, Subcomplex.lift_ι, ← hF']
    refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun x => ?_)
    refine (hL Δ ⟨_, mem 1 Δ x⟩ _).trans ((hglue Δ _).trans ?_)
    exact if_neg (show ¬ (1 : Fin 2) = 0 by decide)
  let id₁ : (Δ[1] : SSet.{u}) _⦋1⦌ := SSet.yonedaEquiv (𝟙 Δ[1])
  let v (c : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm c
  have hv₁ : (Δ[1] : SSet.{u}).δ 1 id₁ = v 0 :=
    stdSimplex.obj₀Equiv.injective (by simp [id₁, v]; rfl)
  have hv₀ : (Δ[1] : SSet.{u}).δ 0 id₁ = v 1 :=
    stdSimplex.obj₀Equiv.injective (by simp [id₁, v]; rfl)
  let P := ((K ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u})
  have hcomp : ∀ (q : (K ⊗ Δ[1] : SSet.{u}) _⦋0⦌),
      IsCoCartesianEdge p (L.app _ ((K ⊗ Δ[1] : SSet.{u}).σ 0 q, id₁)) := fun q => by
    refine (congrArg (IsCoCartesianEdge p) ?_).mp (hLc q)
    exact congrArg (L.app _) (Prod.ext (const_app_one (A := Δ[1]) q id₁) rfl)
  have hflat : IsCoCartesianEdge p
      (L.app _ ((K.σ 0 k, id₁), (Δ[1] : SSet.{u}).σ 0 (v 0))) := by
    refine (congrArg (IsCoCartesianEdge p) ?_).mp
      (isCoCartesianEdge_σ_zero hp.1 ((ι₀ ≫ G).app _ k))
    refine (σ_naturality_apply (ι₀ ≫ G) 0 k).symm.trans ?_
    refine Eq.trans ?_ (congrArg (L.app _) (Prod.ext rfl
      (const_app_one (A := (K ⊗ Δ[1] : SSet.{u})) (v 0) (K.σ 0 k, id₁))))
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hL₀ (op ⦋1⦌))
      ((K.σ 0 k, id₁) : (K ⊗ Δ[1] : SSet.{u}) _⦋1⦌)).symm
  have hd : IsCoCartesianEdge p (L.app _ ((K.σ 0 k, id₁), id₁)) := by
    let T : P _⦋2⦌ := ((K.σ 0 (K.σ 0 k), (Δ[1] : SSet.{u}).σ 1 id₁), (Δ[1] : SSet.{u}).σ 0 id₁)
    have d₂ : P.δ 2 T = ((K.σ 0 k, id₁), (Δ[1] : SSet.{u}).σ 0 (v 0)) :=
      Prod.ext (Prod.ext ((δ_comp_σ_of_gt_apply (S := K) (i := (1 : Fin 2)) (j := (0 : Fin 1))
          (by decide) _).trans (congrArg _ (δ_comp_σ_succ_apply (S := K) (0 : Fin 1) k)))
          (δ_comp_σ_succ_apply (S := (Δ[1] : SSet.{u})) (1 : Fin 2) id₁))
        ((δ_comp_σ_of_gt_apply (S := (Δ[1] : SSet.{u})) (i := (1 : Fin 2)) (j := (0 : Fin 1))
          (by decide) id₁).trans (congrArg _ hv₁))
    have d₀ : P.δ 0 T = ((K ⊗ Δ[1] : SSet.{u}).σ 0 (k, v 1), id₁) :=
      Prod.ext (Prod.ext (δ_comp_σ_self_apply (S := K) (0 : Fin 2) _)
          ((δ_comp_σ_of_le_apply (S := (Δ[1] : SSet.{u})) (i := (0 : Fin 2)) (j := (0 : Fin 1))
            le_rfl id₁).trans (congrArg _ hv₀)))
        (δ_comp_σ_self_apply (S := (Δ[1] : SSet.{u})) (0 : Fin 2) id₁)
    have d₁ : P.δ 1 T = ((K.σ 0 k, id₁), id₁) :=
      Prod.ext (Prod.ext (δ_comp_σ_succ_apply (S := K) (0 : Fin 2) _)
          (δ_comp_σ_self_apply (S := (Δ[1] : SSet.{u})) (1 : Fin 2) id₁))
        (δ_comp_σ_succ_apply (S := (Δ[1] : SSet.{u})) (0 : Fin 2) id₁)
    have := IsCoCartesianEdge.comp_triangle hp.1 (L.app _ T)
      (by rw [← δ_naturality_apply, d₂]; exact hflat)
      (by rw [← δ_naturality_apply, d₀]; exact hcomp _)
    rwa [← δ_naturality_apply, d₁] at this
  let T : P _⦋2⦌ := ((K.σ 0 (K.σ 0 k), (Δ[1] : SSet.{u}).σ 0 id₁), (Δ[1] : SSet.{u}).σ 1 id₁)
  have d₂ : P.δ 2 T = ((K ⊗ Δ[1] : SSet.{u}).σ 0 (k, v 0), id₁) :=
    Prod.ext (Prod.ext ((δ_comp_σ_of_gt_apply (S := K) (i := (1 : Fin 2)) (j := (0 : Fin 1))
        (by decide) _).trans (congrArg _ (δ_comp_σ_succ_apply (S := K) (0 : Fin 1) k)))
        ((δ_comp_σ_of_gt_apply (S := (Δ[1] : SSet.{u})) (i := (1 : Fin 2)) (j := (0 : Fin 1))
          (by decide) id₁).trans (congrArg _ hv₁)))
      (δ_comp_σ_succ_apply (S := (Δ[1] : SSet.{u})) (1 : Fin 2) id₁)
  have d₁ : P.δ 1 T = ((K.σ 0 k, id₁), id₁) :=
    Prod.ext (Prod.ext (δ_comp_σ_succ_apply (S := K) (0 : Fin 2) _)
        (δ_comp_σ_succ_apply (S := (Δ[1] : SSet.{u})) (0 : Fin 2) id₁))
      (δ_comp_σ_self_apply (S := (Δ[1] : SSet.{u})) (1 : Fin 2) id₁)
  have d₀ : P.δ 0 T = ((K.σ 0 k, id₁), (Δ[1] : SSet.{u}).σ 0 (v 1)) :=
    Prod.ext (Prod.ext (δ_comp_σ_self_apply (S := K) (0 : Fin 2) _)
        (δ_comp_σ_self_apply (S := (Δ[1] : SSet.{u})) (0 : Fin 2) id₁))
      ((δ_comp_σ_of_le_apply (S := (Δ[1] : SSet.{u})) (i := (0 : Fin 2)) (j := (0 : Fin 1))
        le_rfl id₁).trans (congrArg _ hv₀))
  have hlast := IsCoCartesianEdge.of_triangle hp.1 (L.app _ T)
    (by rw [← δ_naturality_apply, d₂]; exact hcomp _)
    (by rw [← δ_naturality_apply, d₁]; exact hd)
  rw [← δ_naturality_apply, d₀] at hlast
  refine (congrArg (IsCoCartesianEdge p) ?_).mp hlast
  exact congrArg (L.app _) (Prod.ext (Prod.ext (const_app_one (A := Δ[1]) k id₁).symm rfl)
    (const_app_one (A := (K ⊗ Δ[1] : SSet.{u})) (v 1) _).symm)

end InfinityCat
