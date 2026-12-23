/-
Coherence of vertical composition.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.VerticalAssoc
import Canon.Lemmas.FieldTheoryResults.ConnesFusion.Coherence
import Canon.Lemmas.VonNeumann.ConnesFusion.Faithful

/-!
# Coherence of vertical composition

The unitors and the associator of vertical composition of sectors over chosen fusions satisfy the
triangle and the pentagon, and the associator meets the unitor of a composite on either side. The
proofs compare values on elementary triples and quadruples.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.IsTopUnit.eq_bottomUnit`: the two unitors of a vacuum sector
  agree.
* `FieldTheoryResults.ConformalNets.Operations.IsAssociatorIso.comp_topUnit`,
  `FieldTheoryResults.ConformalNets.Operations.IsAssociatorIso.comp_bottomUnit`,
  `FieldTheoryResults.ConformalNets.Operations.IsAssociatorIso.triangle`: the three unit laws.
* `FieldTheoryResults.ConformalNets.Operations.IsAssociatorIso.pentagon`: the pentagon.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet VonNeumannAlgebra.StandardForm Filter Topology

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

namespace Operations

variable {O : Operations} {A B : FiniteNet} {D E F G N : Defect A B} {H : DefectSector D E}
  {K : DefectSector E F} {L : DefectSector F G} {M : DefectSector G N}

/-- The bounded vector `v ↦ ξ ⊠ η v` of a vertical composite. -/
def verticalVector (O : Operations) (H : DefectSector D E) (K : DefectSector E F)
    (ξ : (O.standard E).boundedVectors H.sector.toBimodule) :
    (O.standard F).boundedVectors K.sector.toBimodule →ₗ[ℂ]
      (O.standard F).boundedVectors (O.vertical H K).sector.toBimodule :=
  (O.standard F).boundedVectorsComp _ (O.verticalFusion_comp_right H K) ∘ₗ
    ConnesFusion.pairVector (O.verticalFusion H K).product ξ

/-- Its values. -/
theorem verticalVector_apply (ξ : (O.standard E).boundedVectors H.sector.toBimodule)
    (η : (O.standard F).boundedVectors K.sector.toBimodule) (v : (O.standard F).space) :
    (O.verticalVector H K ξ η).1 v =
      (O.verticalFusion H K).iso ((O.verticalFusion H K).product.tmul ξ (η.1 v)) := rfl

/-- The associator carries `(ξ ⊠ η) ⊠ ζ` to `ξ ⊠ (η ⊠ ζ)`. -/
theorem IsAssociatorIso.apply {e} (h : O.IsAssociatorIso H K L e)
    (ξ : (O.standard E).boundedVectors H.sector.toBimodule)
    (η : (O.standard F).boundedVectors K.sector.toBimodule)
    (θ : (O.standard F).boundedVectors (O.vertical H K).sector.toBimodule) (ζ : L.sector.space)
    (hθ : ∀ v, θ.1 v =
      (O.verticalFusion H K).iso ((O.verticalFusion H K).product.tmul ξ (η.1 v))) :
    SectorHom.toCLM e.hom ((O.verticalFusion (O.vertical H K) L).iso
        ((O.verticalFusion (O.vertical H K) L).product.tmul θ ζ)) =
      (O.verticalFusion H (O.vertical K L)).iso
        ((O.verticalFusion H (O.vertical K L)).product.tmul ξ
          ((O.verticalFusion K L).iso ((O.verticalFusion K L).product.tmul η ζ))) :=
  (LinearIsometryEquiv.symm_apply_eq _).1 (h.2.2.map_tmul ξ η θ ζ hθ)

/-- A bounded vector of a vacuum sector is read by the standard form as an element of the
algebra. -/
theorem exists_vacuum_coord (ξ : (O.standard D).boundedVectors (O.vacuum D).sector.toBimodule) :
    ∃ n, ∀ v, ξ.1 v = O.vacuumIso D ((O.standard D).rep n v) := by
  let u := O.vacuumIso D
  have hr := (O.isBimoduleUnitary_vacuumIso D).2
  have hmem : (u.symm : (O.vacuum D).sector.space →L[ℂ] (O.standard D).space) ∘L ξ.1 ∈
      (O.standard D).boundedVectors (O.standard D).toBimodule :=
    mem_boundedVectors.2 fun y => ContinuousLinearMap.ext fun v => by
      show u.symm (ξ.1 (((O.standard D).right y).unop v)) =
        ((O.standard D).right y).unop (u.symm (ξ.1 v))
      exact ((congrArg u.symm (DFunLike.congr_fun (mem_boundedVectors.1 ξ.2 y) v)).trans
        (congrArg (fun z => u.symm (((O.vacuum D).sector.toBimodule.right y).unop z))
          (u.apply_symm_apply (ξ.1 v)).symm)).trans
        ((congrArg u.symm (hr y _).symm).trans (u.symm_apply_apply _))
  obtain ⟨n, hn⟩ := ConnesFusion.exists_rep_eq (S := O.standard D) ⟨_, hmem⟩
  exact ⟨n, fun v => (u.apply_symm_apply _).symm.trans
    (congrArg u (DFunLike.congr_fun hn v).symm)⟩

/-- The value of vertical composition over the identity of the middle defect, on elementary
vectors. -/
theorem IsVerticalValue.apply {H' : DefectSector D E} {K' : DefectSector E F}
    {f : SectorHom ⟨A, B, D, E, H⟩ ⟨A, B, D, E, H'⟩}
    {g : SectorHom ⟨A, B, E, F, K⟩ ⟨A, B, E, F, K'⟩}
    (hg : SectorObj.upperFunctor.map g = 𝟙 (⟨A, B, E⟩ : DefectObj))
    {T : (O.vertical H K).sector.space →L[ℂ] (O.vertical H' K').sector.space}
    (h : O.IsVerticalValue f g T) (ξ : (O.standard E).boundedVectors H.sector.toBimodule)
    (ξ' : (O.standard E).boundedVectors H'.sector.toBimodule) (η : K.sector.space)
    (hξ : ∀ v, ξ'.1 v = f.toCLM (ξ.1 v)) :
    T ((O.verticalFusion H K).iso ((O.verticalFusion H K).product.tmul ξ η)) =
      (O.verticalFusion H' K').iso
        ((O.verticalFusion H' K').product.tmul ξ' (g.toCLM η)) := by
  obtain ⟨W, hT⟩ := h
  have hσ : ∀ x, g.upper.hom BiInterval.standard x = x := fun x =>
    congrArg (fun q : DefectHom _ _ => q.iso.hom BiInterval.standard x) hg
  obtain rfl : W = LinearIsometryEquiv.refl ℂ _ :=
    hT.isCanonicalUnitary.unique (g.upper.bijective BiInterval.standard)
      ⟨fun x v => congrArg (fun y => (O.standard E).rep y v) (hσ x).symm, fun _ => Iff.rfl⟩
  exact (LinearIsometryEquiv.symm_apply_eq _).1 (hT.map_tmul ξ ξ' η hξ)

/-- **The two unitors of a vacuum sector are equal.** -/
theorem IsTopUnit.eq_bottomUnit {e e'} (h : O.IsTopUnit (O.vacuum D) e)
    (h' : O.IsBottomUnit (O.vacuum D) e') : e = e' := by
  refine Iso.ext (sectorHom_eq (h.1.trans h'.1.symm) (h.2.1.trans h'.2.1.symm)
    (DFunLike.congr_fun ?_))
  have key : SectorHom.toCLM e.hom ∘L ((O.verticalFusion (O.vacuum D) (O.vacuum D)).iso :
        (O.verticalFusion (O.vacuum D) (O.vacuum D)).product.toBimodule.space →L[ℂ]
          (O.vertical (O.vacuum D) (O.vacuum D)).sector.space) =
      SectorHom.toCLM e'.hom ∘L ((O.verticalFusion (O.vacuum D) (O.vacuum D)).iso :
        (O.verticalFusion (O.vacuum D) (O.vacuum D)).product.toBimodule.space →L[ℂ]
          (O.vertical (O.vacuum D) (O.vacuum D)).sector.space) := by
    refine (O.verticalFusion (O.vacuum D) (O.vacuum D)).product.ext_tmul fun ξ η => ?_
    obtain ⟨n, hn⟩ := exists_vacuum_coord ξ
    obtain ⟨w, rfl⟩ := (O.vacuumIso D).surjective η
    exact (h.2.2.map_tmul ξ n _ hn).trans ((((O.isBimoduleUnitary_vacuumIso D).1 n w).symm.trans
      (hn w).symm).trans (h'.2.2.map_tmul ξ w).symm)
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨z, rfl⟩ := (O.verticalFusion (O.vacuum D) (O.vacuum D)).iso.surjective v
  exact DFunLike.congr_fun key z

/-- **The associator followed by the upper unitor of the composite** is the upper unitor of the
first sector, fused with the identity. -/
theorem IsAssociatorIso.comp_topUnit {a t t'}
    (ha : O.IsAssociatorIso (O.vacuum D) H K a) (ht : O.IsTopUnit H t)
    (ht' : O.IsTopUnit (O.vertical H K) t')
    {k : SectorHom ⟨A, B, D, F, O.vertical (O.vertical (O.vacuum D) H) K⟩
      ⟨A, B, D, F, O.vertical H K⟩}
    (hu : SectorObj.upperFunctor.map k = 𝟙 (⟨A, B, D⟩ : DefectObj))
    (hl : SectorObj.lowerFunctor.map k = 𝟙 (⟨A, B, F⟩ : DefectObj))
    (hk : O.IsVerticalValue t.hom (SectorHom.id ⟨A, B, E, F, K⟩) k.toCLM) :
    a.hom ≫ t'.hom = k := by
  refine sectorHom_eq ?_ ?_ (DFunLike.congr_fun (eq_of_triples fun ξ η θ ζ hθ => ?_))
  · rw [Functor.map_comp, ha.1, ht'.1]
    exact (Category.id_comp _).trans hu.symm
  · rw [Functor.map_comp, ha.2.1, ht'.2.1]
    exact (Category.id_comp _).trans hl.symm
  · obtain ⟨n, hn⟩ := exists_vacuum_coord ξ
    let η' : (O.standard E).boundedVectors H.sector.toBimodule :=
      (O.standard E).boundedVectorsComp (H.sector.toBimodule.left n)
        (ConnesFusion.left_comp_right H.sector.toBimodule n) η
    show SectorHom.toCLM t'.hom (SectorHom.toCLM a.hom _) = k.toCLM _
    refine ((congrArg (SectorHom.toCLM t'.hom) (ha.apply ξ η θ ζ hθ)).trans
      (ht'.2.2.map_tmul ξ n _ hn)).trans ?_
    refine Eq.trans ?_ (IsVerticalValue.apply rfl hk θ η' ζ fun v => Eq.symm
      ((congrArg (SectorHom.toCLM t.hom) (hθ v)).trans (ht.2.2.map_tmul ξ n _ hn))).symm
    refine ((O.verticalFusion H K).isBimoduleUnitary.1 n _).symm.trans
      (congrArg (O.verticalFusion H K).iso ?_)
    exact (O.verticalFusion H K).product.left_tmul_comp n η ζ

/-- **The associator followed by the lower unitor inside** is the lower unitor of the composite. -/
theorem IsAssociatorIso.comp_bottomUnit {a b b'}
    (ha : O.IsAssociatorIso H K (O.vacuum F) a) (hb : O.IsBottomUnit K b)
    (hb' : O.IsBottomUnit (O.vertical H K) b')
    {k : SectorHom ⟨A, B, D, F, O.vertical H (O.vertical K (O.vacuum F))⟩
      ⟨A, B, D, F, O.vertical H K⟩}
    (hu : SectorObj.upperFunctor.map k = 𝟙 (⟨A, B, D⟩ : DefectObj))
    (hl : SectorObj.lowerFunctor.map k = 𝟙 (⟨A, B, F⟩ : DefectObj))
    (hk : O.IsVerticalValue (SectorHom.id ⟨A, B, D, E, H⟩) b.hom k.toCLM) :
    a.hom ≫ k = b'.hom := by
  refine sectorHom_eq ?_ ?_ (DFunLike.congr_fun (eq_of_triples fun ξ η θ ζ hθ => ?_))
  · rw [Functor.map_comp, ha.1, hu]
    exact (Category.id_comp _).trans hb'.1.symm
  · rw [Functor.map_comp, ha.2.1, hl]
    exact (Category.id_comp _).trans hb'.2.1.symm
  · obtain ⟨w, rfl⟩ := (O.vacuumIso F).surjective ζ
    show k.toCLM (SectorHom.toCLM a.hom _) = SectorHom.toCLM b'.hom _
    refine ((congrArg k.toCLM (ha.apply ξ η θ _ hθ)).trans
      (IsVerticalValue.apply hb.1 hk ξ ξ _ fun _ => rfl)).trans ?_
    refine Eq.trans (congrArg (fun z => (O.verticalFusion H K).iso
      ((O.verticalFusion H K).product.tmul ξ z)) (hb.2.2.map_tmul η w)) ?_
    exact ((hb'.2.2.map_tmul θ w).trans (hθ w)).symm

/-- **The triangle.** -/
theorem IsAssociatorIso.triangle {a t b}
    (ha : O.IsAssociatorIso H (O.vacuum E) K a) (ht : O.IsTopUnit K t) (hb : O.IsBottomUnit H b)
    {k : SectorHom ⟨A, B, D, F, O.vertical H (O.vertical (O.vacuum E) K)⟩
      ⟨A, B, D, F, O.vertical H K⟩}
    {l : SectorHom ⟨A, B, D, F, O.vertical (O.vertical H (O.vacuum E)) K⟩
      ⟨A, B, D, F, O.vertical H K⟩}
    (hu : SectorObj.upperFunctor.map k = 𝟙 (⟨A, B, D⟩ : DefectObj))
    (hl : SectorObj.lowerFunctor.map k = 𝟙 (⟨A, B, F⟩ : DefectObj))
    (hk : O.IsVerticalValue (SectorHom.id ⟨A, B, D, E, H⟩) t.hom k.toCLM)
    (hu' : SectorObj.upperFunctor.map l = 𝟙 (⟨A, B, D⟩ : DefectObj))
    (hl' : SectorObj.lowerFunctor.map l = 𝟙 (⟨A, B, F⟩ : DefectObj))
    (hk' : O.IsVerticalValue b.hom (SectorHom.id ⟨A, B, E, F, K⟩) l.toCLM) :
    a.hom ≫ k = l := by
  refine sectorHom_eq ?_ ?_ (DFunLike.congr_fun (eq_of_triples fun ξ η θ ζ hθ => ?_))
  · rw [Functor.map_comp, ha.1, hu]
    exact (Category.id_comp _).trans hu'.symm
  · rw [Functor.map_comp, ha.2.1, hl]
    exact (Category.id_comp _).trans hl'.symm
  · obtain ⟨n, hn⟩ := exists_vacuum_coord η
    have hmem : (ξ.1 : (O.standard E).space →L[ℂ] H.sector.space) ∘L (O.standard E).rep n ∈
        (O.standard E).boundedVectors H.sector.toBimodule :=
      comp_rep_mem_boundedVectors ξ n
    show k.toCLM (SectorHom.toCLM a.hom _) = l.toCLM _
    refine ((congrArg k.toCLM (ha.apply ξ η θ ζ hθ)).trans
      (IsVerticalValue.apply ht.1 hk ξ ξ _ fun _ => rfl)).trans ?_
    refine (congrArg (fun z => (O.verticalFusion H K).iso
      ((O.verticalFusion H K).product.tmul ξ z)) (ht.2.2.map_tmul η n ζ hn)).trans ?_
    refine Eq.trans ?_ (IsVerticalValue.apply rfl hk' θ ⟨_, hmem⟩ ζ fun v => Eq.symm
      (((congrArg (SectorHom.toCLM b.hom) (hθ v)).trans (congrArg
        (fun z => SectorHom.toCLM b.hom ((O.verticalFusion H (O.vacuum E)).iso
          ((O.verticalFusion H (O.vacuum E)).product.tmul ξ z))) (hn v))).trans
        (hb.2.2.map_tmul ξ _))).symm
    exact congrArg (O.verticalFusion H K).iso
      ((O.verticalFusion H K).product.tmul_balanced ξ ⟨_, hmem⟩ n ζ rfl).symm

/-- Operators on a composite of four sectors that agree on elementary quadruples are equal. -/
theorem eq_of_quadruples {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {S T : (O.vertical (O.vertical (O.vertical H K) L) M).sector.space →L[ℂ] X}
    (h : ∀ (ξ : (O.standard E).boundedVectors H.sector.toBimodule) η
      (ζ : (O.standard G).boundedVectors L.sector.toBimodule) w,
      let θ := O.verticalVector (O.vertical H K) L (O.verticalVector H K ξ η) ζ
      S ((O.verticalFusion (O.vertical (O.vertical H K) L) M).iso
          ((O.verticalFusion (O.vertical (O.vertical H K) L) M).product.tmul θ w)) =
        T ((O.verticalFusion (O.vertical (O.vertical H K) L) M).iso
          ((O.verticalFusion (O.vertical (O.vertical H K) L) M).product.tmul θ w))) : S = T := by
  refine eq_of_triples fun θ ζ θ₂ w hθ₂ => ?_
  obtain rfl : θ₂ = O.verticalVector (O.vertical H K) L θ ζ :=
    Subtype.ext (ContinuousLinearMap.ext hθ₂)
  let c := O.verticalFusion H K
  let c₁ := O.verticalFusion (O.vertical H K) L
  let c₂ := O.verticalFusion (O.vertical (O.vertical H K) L) M
  let g : (O.standard F).boundedVectors c.product.toBimodule →ₗ[ℂ]
      (O.standard G).boundedVectors (O.vertical (O.vertical H K) L).sector.toBimodule :=
    { toFun := fun θ₀ => O.verticalVector (O.vertical H K) L
        ((O.standard F).boundedVectorsComp _ (O.verticalFusion_comp_right H K) θ₀) ζ
      map_add' := fun a b => Subtype.ext (ContinuousLinearMap.ext fun v => by
        show c₁.iso (c₁.product.tmul _ _) = c₁.iso (c₁.product.tmul _ _) +
          c₁.iso (c₁.product.tmul _ _)
        rw [← map_add, map_add, c₁.product.add_tmul])
      map_smul' := fun z a => Subtype.ext (ContinuousLinearMap.ext fun v => by
        show c₁.iso (c₁.product.tmul _ _) = z • c₁.iso (c₁.product.tmul _ _)
        rw [← map_smul, map_smul, c₁.product.smul_tmul]) }
  let R : (O.vertical (O.vertical (O.vertical H K) L) M).sector.space →L[ℂ] X := S - T
  let f : (O.standard F).boundedVectors c.product.toBimodule →ₗ[ℂ] X :=
    ((R ∘L (c₂.iso : c₂.product.toBimodule.space →L[ℂ] _) :
        c₂.product.toBimodule.space →L[ℂ] X) : c₂.product.toBimodule.space →ₗ[ℂ] X) ∘ₗ
      (c₂.product.tmulₗ.flip w ∘ₗ g)
  have hf : f = 0 := by
    refine ConnesFusion.eq_zero_of_pairVector c.product f (fun {α l} d r hr hd => ?_)
      fun ξ η => sub_eq_zero.2 (h ξ η ζ w)
    have hn : ∀ a, ‖(g (d a)).1‖ ≤ |r| * ‖ζ.1‖ := fun a =>
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => by
        show ‖c₁.iso (c₁.product.tmul _ (ζ.1 v))‖ ≤ _
        rw [c₁.iso.norm_map, mul_assoc]
        refine (c₁.product.norm_tmul_le _ (ζ.1 v)).trans (mul_le_mul ?_ (ζ.1.le_opNorm v)
          (norm_nonneg _) (abs_nonneg r))
        refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg r) fun u => ?_
        show ‖c.iso ((d a).1 u)‖ ≤ _
        rw [c.iso.norm_map]
        exact ((d a).1.le_opNorm u).trans
          (mul_le_mul_of_nonneg_right ((hr a).trans (le_abs_self r)) (norm_nonneg _))
    have hn₁ : ∀ a, ‖(((O.standard F).boundedVectorsComp _ (O.verticalFusion_comp_right H K) (d a) :
        (O.standard F).boundedVectors (O.vertical H K).sector.toBimodule)).1‖ ≤ r := fun a =>
      ContinuousLinearMap.opNorm_le_bound _
      ((norm_nonneg _).trans (hr a)) fun u => by
        show ‖c.iso ((d a).1 u)‖ ≤ _
        rw [c.iso.norm_map]
        exact ((d a).1.le_opNorm u).trans (mul_le_mul_of_nonneg_right (hr a) (norm_nonneg _))
    have h₁ : ∀ v, Tendsto (fun a => (g (d a)).1 v) l (𝓝 0) := fun v => by
      have hv := (c₁.iso.continuous.tendsto _).comp (c₁.product.tendsto_tmul_zero
        (fun a => (O.standard F).boundedVectorsComp _ (O.verticalFusion_comp_right H K) (d a))
        hn₁ (fun u => by
          have := (c.iso.continuous.tendsto _).comp (hd u)
          rw [map_zero] at this
          exact this) (ζ.1 v))
      rw [map_zero] at hv
      exact hv
    have h₂ := ((R ∘L (c₂.iso : c₂.product.toBimodule.space →L[ℂ] _)).continuous.tendsto _).comp
      (c₂.product.tendsto_tmul_zero (fun a => g (d a)) hn h₁ w)
    rw [map_zero] at h₂
    exact h₂
  let θ₀ : (O.standard F).boundedVectors c.product.toBimodule :=
    ⟨(c.iso.symm : (O.vertical H K).sector.space →L[ℂ] c.product.toBimodule.space) ∘L θ.1,
      mem_boundedVectors.2 fun y => ContinuousLinearMap.ext fun v => by
        refine c.iso.injective ((c.iso.apply_symm_apply _).trans ?_)
        refine (DFunLike.congr_fun (mem_boundedVectors.1 θ.2 y) v).trans ?_
        refine Eq.trans ?_ (c.isBimoduleUnitary.2 y (c.iso.symm (θ.1 v))).symm
        exact congrArg _ (c.iso.apply_symm_apply _).symm⟩
  have hθ : (O.standard F).boundedVectorsComp _ (O.verticalFusion_comp_right H K) θ₀ = θ :=
    Subtype.ext (ContinuousLinearMap.ext fun v => c.iso.apply_symm_apply (θ.1 v))
  have := LinearMap.congr_fun hf θ₀
  rw [← hθ]
  exact sub_eq_zero.1 this

/-- **The pentagon.** -/
theorem IsAssociatorIso.pentagon {a₁ a₂ b₁ b₂ b₃}
    (ha₁ : O.IsAssociatorIso (O.vertical H K) L M a₁)
    (ha₂ : O.IsAssociatorIso H K (O.vertical L M) a₂) (hb₁ : O.IsAssociatorIso H K L b₁)
    (hb₂ : O.IsAssociatorIso H (O.vertical K L) M b₂) (hb₃ : O.IsAssociatorIso K L M b₃)
    {k : SectorHom ⟨A, B, D, N, O.vertical (O.vertical (O.vertical H K) L) M⟩
      ⟨A, B, D, N, O.vertical (O.vertical H (O.vertical K L)) M⟩}
    {l : SectorHom ⟨A, B, D, N, O.vertical H (O.vertical (O.vertical K L) M)⟩
      ⟨A, B, D, N, O.vertical H (O.vertical K (O.vertical L M))⟩}
    (hu : SectorObj.upperFunctor.map k = 𝟙 (⟨A, B, D⟩ : DefectObj))
    (hl : SectorObj.lowerFunctor.map k = 𝟙 (⟨A, B, N⟩ : DefectObj))
    (hk : O.IsVerticalValue b₁.hom (SectorHom.id ⟨A, B, G, N, M⟩) k.toCLM)
    (hu' : SectorObj.upperFunctor.map l = 𝟙 (⟨A, B, D⟩ : DefectObj))
    (hl' : SectorObj.lowerFunctor.map l = 𝟙 (⟨A, B, N⟩ : DefectObj))
    (hk' : O.IsVerticalValue (SectorHom.id ⟨A, B, D, E, H⟩) b₃.hom l.toCLM) :
    a₁.hom ≫ a₂.hom = (k : (⟨A, B, D, N, _⟩ : SectorObj) ⟶ ⟨A, B, D, N, _⟩) ≫ b₂.hom ≫ l := by
  refine sectorHom_eq ?_ ?_ (DFunLike.congr_fun (eq_of_quadruples fun ξ η ζ w => ?_))
  · rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, ha₁.1, ha₂.1, hb₂.1, hu, hu']
    exact (congrArg (𝟙 (⟨A, B, D⟩ : DefectObj) ≫ ·) (Category.id_comp (𝟙 _))).symm
  · rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, ha₁.2.1, ha₂.2.1, hb₂.2.1, hl, hl']
    exact (congrArg (𝟙 (⟨A, B, N⟩ : DefectObj) ≫ ·) (Category.id_comp (𝟙 _))).symm
  · show SectorHom.toCLM a₂.hom (SectorHom.toCLM a₁.hom _) =
      l.toCLM (SectorHom.toCLM b₂.hom (k.toCLM _))
    refine ((congrArg (SectorHom.toCLM a₂.hom) (ha₁.apply _ ζ _ w fun _ => rfl)).trans
      (ha₂.apply ξ η _ _ fun _ => rfl)).trans (Eq.symm ?_)
    refine (congrArg (fun z => l.toCLM (SectorHom.toCLM b₂.hom z)) (IsVerticalValue.apply rfl hk
      (O.verticalVector (O.vertical H K) L (O.verticalVector H K ξ η) ζ)
      (O.verticalVector H (O.vertical K L) ξ (O.verticalVector K L η ζ)) w fun v =>
        (hb₁.apply ξ η (O.verticalVector H K ξ η) (ζ.1 v) fun _ => rfl).symm)).trans ?_
    refine (congrArg l.toCLM (hb₂.apply ξ (O.verticalVector K L η ζ) _ _ fun _ => rfl)).trans ?_
    refine (IsVerticalValue.apply hb₃.1 hk' ξ ξ _ fun _ => rfl).trans ?_
    exact congrArg (fun z => (O.verticalFusion H (O.vertical K (O.vertical L M))).iso
      ((O.verticalFusion H (O.vertical K (O.vertical L M))).product.tmul ξ z))
      (hb₃.apply η ζ _ w fun _ => rfl)

end Operations

end FieldTheoryResults.ConformalNets

end
