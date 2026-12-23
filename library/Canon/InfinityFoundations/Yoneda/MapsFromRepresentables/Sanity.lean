import Canon.AlgebraicTopology.SimplicialSet.TwistedArrow.Sanity
import Canon.InfinityFoundations.Yoneda.MapsFromRepresentables
import Canon.InfinityFoundations.MappingSpace.Sanity
import Canon.Lemmas.FurtherTheory.Yoneda.ArrowsCofinal
import Canon.Lemmas.InfinityCat.CofinalAdjoint
import Canon.Lemmas.InfinityCat.ElementsPullback

/-!
# Tests for the maps out of the values of a functor

The maps out of the values of a functor `u` over `(c, b)` are the edges `u c ⟶ b`; along an identity
they are the twisted arrows.  For infinity-categories they form a left fibration whose fibres are
the mapping spaces, and the arrows of the source are right cofinal in them.  For an ordinary functor
`F` they are the nerve of the category of triples `(a, b, F a ⟶ b)`.
-/

namespace InfinityFoundations

namespace YonedaSanity

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite SSet
open AugmentedSimplexCategory (tensorObjOf)
open MappingSpaceSanity (pullback_exists pullback_ext)

variable {B C : SSet.{w + 1}}

/-- The points of the maps out of the values of `u : C ⟶ B` over `(c, b)` are the edges from
`u c` to `b`. -/
theorem exists_mapsFromRepresentables_eq_iff (u : C ⟶ B) (c : C _⦋0⦌) (b : B _⦋0⦌) :
    (∃ s, (mapsFromRepresentables.proj u).app _ s = (opObjEquiv.symm c, b)) ↔
      Nonempty (Edge (u.app _ c) b) := by
  constructor
  · rintro ⟨s, hs⟩
    let e := (pullback.fst (twistedDiagonal B) (opFunctor.map u ▷ B)).app _ s
    obtain ⟨h₁, h₀⟩ := SSet.twistedDiagonal_app_zero _ e
    have hw : (twistedDiagonal B).app _ e =
        (opFunctor.map u ▷ B).app _ ((mapsFromRepresentables.proj u).app _ s) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
        (f := twistedDiagonal B) (g := opFunctor.map u ▷ B)) _) s
    rw [hs] at hw
    exact ⟨Edge.mk e (h₁.symm.trans (congrArg Prod.fst hw))
      (h₀.symm.trans (congrArg Prod.snd hw))⟩
  · rintro ⟨e⟩
    obtain ⟨a, h₁, h₂⟩ := pullback_exists (n := ⦋0⦌) (twistedDiagonal B)
      (opFunctor.map u ▷ B) e.edge (opObjEquiv.symm c, b)
      (Prod.ext ((SSet.twistedDiagonal_app_zero _ _).1.trans e.src_eq)
        ((SSet.twistedDiagonal_app_zero _ _).2.trans e.tgt_eq))
    exact ⟨a, h₂⟩

/-- For an endomorphism `u` the maps over `(c, b)` are the edges from `u c` to `b`. -/
theorem exists_mapsFromRepresentables_endomorphism_eq_iff (u : B ⟶ B) (c b : B _⦋0⦌) :
    (∃ s, (mapsFromRepresentables.proj u).app _ s = (opObjEquiv.symm c, b)) ↔
      Nonempty (Edge (u.app _ c) b) :=
  exists_mapsFromRepresentables_eq_iff u c b

/-- A map `e : u c ⟶ b` is reached from the identity of `u c` by an edge over `(c, e)` of the
maps out of the values of `u`. -/
theorem exists_edge_from_identity (u : C ⟶ B) (c : C _⦋0⦌) {b : B _⦋0⦌}
    (e : Edge (u.app _ c) b) :
    ∃ s : (mapsFromRepresentables u) _⦋0⦌,
      (pullback.fst (twistedDiagonal B) (opFunctor.map u ▷ B)).app (op ⦋0⦌) s =
        (e.edge : (edgewiseSubdivision.obj B) _⦋0⦌) ∧
      ∃ a : Edge ((mapsFromRepresentables.ofArrows u).app _
          ((Edge.id c).edge : (edgewiseSubdivision.obj C) _⦋0⦌)) s,
        (mapsFromRepresentables.proj u).app _ a.edge =
          (opObjEquiv.symm (C.σ 0 c), e.edge) := by
  let ρ : tensorObjOf (SimplexCategory.rev.obj ⦋1⦌) ⦋1⦌ ⟶ ⦋1⦌ :=
    SimplexCategory.Hom.mk ⟨(![0, 0, 0, 1] : Fin 4 → Fin 2), by decide⟩
  let t : (edgewiseSubdivision.obj B) _⦋1⦌ := B.map ρ.op e.edge
  have hid : (Edge.id (u.app (op ⦋0⦌) c)).edge =
      B.map (SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (1 : Fin 2)).op e.edge := by
    rw [op_comp, Functor.map_comp]
    exact (congrArg (B.σ 0) e.src_eq).symm
  -- the faces of `t`
  have hface : ∀ {p : SimplexCategory} (g : p ⟶ tensorObjOf (SimplexCategory.rev.obj ⦋1⦌) ⦋1⦌)
      (f : p ⟶ ⦋1⦌), (∀ i, (g ≫ ρ).toOrderHom i = f.toOrderHom i) →
      B.map g.op (B.map ρ.op e.edge) = B.map f.op e.edge := fun g f h => by
    rw [← (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext h)) : g ≫ ρ = f), op_comp,
      Functor.map_comp]
    rfl
  have ht : (twistedDiagonal B).app (op ⦋1⦌) t =
      (opFunctor.map u ▷ B).app (op ⦋1⦌) (opObjEquiv.symm (C.σ 0 c), e.edge) := by
    refine Prod.ext (opObjEquiv.injective ?_) ?_
    · refine Eq.trans ?_ ((hid.symm.trans rfl).trans (SSet.σ_naturality_apply u 0 c).symm)
      exact hface _ _ fun (i : Fin 2) => by fin_cases i <;> rfl
    · exact (hface _ (𝟙 _) fun (i : Fin 2) => by fin_cases i <;> rfl).trans
        (ConcreteCategory.congr_hom (B.map_id _) e.edge)
  have hfst : mapsFromRepresentables.ofArrows u ≫ pullback.fst _ _ = edgewiseSubdivision.map u :=
    pullback.lift_fst _ _ _
  have hsnd : mapsFromRepresentables.ofArrows u ≫ mapsFromRepresentables.proj u =
      twistedDiagonal C ≫ (C.op ◁ u) :=
    pullback.lift_snd _ _ _
  obtain ⟨a, ha, ha'⟩ := pullback_exists (n := ⦋1⦌) (twistedDiagonal B)
    (opFunctor.map u ▷ B) t _ ht
  refine ⟨(mapsFromRepresentables u).δ 0 a, ?_, Edge.mk a (pullback_ext (n := ⦋0⦌) ?_ ?_) rfl,
    ha'⟩
  · refine ((SSet.δ_naturality_apply (pullback.fst (twistedDiagonal B) (opFunctor.map u ▷ B)) 0
      (a : (mapsFromRepresentables u) _⦋1⦌)).trans
        (congrArg ((edgewiseSubdivision.obj B).δ 0) ha)).trans ?_
    exact (hface _ (𝟙 _) fun (i : Fin 2) => by fin_cases i <;> rfl).trans
      (ConcreteCategory.congr_hom (B.map_id _) e.edge)
  · refine ((SSet.δ_naturality_apply (pullback.fst (twistedDiagonal B) (opFunctor.map u ▷ B)) 1
      (a : (mapsFromRepresentables u) _⦋1⦌)).trans
        (congrArg ((edgewiseSubdivision.obj B).δ 1) ha)).trans ?_
    refine Eq.trans ?_ ((SSet.σ_naturality_apply u 0 c).symm.trans (ConcreteCategory.congr_hom
      (NatTrans.congr_app hfst (op ⦋0⦌))
      ((Edge.id c).edge : (edgewiseSubdivision.obj C) _⦋0⦌)).symm)
    refine Eq.trans ?_ hid.symm
    exact hface _ _ fun (i : Fin 2) => by fin_cases i <;> rfl
  · refine ((SSet.δ_naturality_apply (mapsFromRepresentables.proj u) 1 a).trans
      (congrArg ((C.op ⊗ B).δ 1) ha')).trans ?_
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app hsnd (op ⦋0⦌))
      ((Edge.id c).edge : (edgewiseSubdivision.obj C) _⦋0⦌)).symm
    obtain ⟨h₁, h₀⟩ := SSet.twistedDiagonal_app_zero C (Edge.id c).edge
    refine Prod.ext ?_ (e.src_eq.trans (congrArg (u.app _) (h₀.trans (Edge.id c).tgt_eq)).symm)
    refine Eq.trans ?_ (h₁.trans (Edge.id c).src_eq).symm
    refine (SSet.op_δ C 1 _).trans ?_
    exact congrArg opObjEquiv.symm (SSet.δ_comp_σ_self_apply (i := (0 : Fin 1)) c)

/-- The maps out of the values are the fibre product of the twisted arrows with `uᵒᵖ × B`, and
`mapsFromRepresentables.proj` is its second leg. -/
theorem isPullback_mapsFromRepresentables (u : C ⟶ B) :
    IsPullback (pullback.fst (twistedDiagonal B) (opFunctor.map u ▷ B))
      (mapsFromRepresentables.proj u) (twistedDiagonal B) (opFunctor.map u ▷ B) :=
  IsPullback.of_hasPullback _ _

/-- For an inclusion `u` no other map to the base completes that square. -/
theorem eq_proj_of_comp_eq (u : C ⟶ B) [Mono u]
    (θ : mapsFromRepresentables u ⟶ C.op ⊗ B)
    (h : pullback.fst (twistedDiagonal B) (opFunctor.map u ▷ B) ≫ twistedDiagonal B =
      θ ≫ (opFunctor.map u ▷ B)) :
    θ = mapsFromRepresentables.proj u := by
  replace h := h.symm.trans (isPullback_mapsFromRepresentables u).w
  have : Mono (opFunctor.map u) := inferInstanceAs (Mono (opEquivalence.functor.map u))
  refine CartesianMonoidalCategory.hom_ext _ _ ((cancel_mono (opFunctor.map u)).1 ?_) ?_
  · have h' := congrArg (· ≫ fst B.op B) h
    simp only [Category.assoc, whiskerRight_fst] at h' ⊢
    exact h'
  · have h' := congrArg (· ≫ snd B.op B) h
    simp only [Category.assoc] at h'
    erw [whiskerRight_snd] at h'
    exact h'

/-- Along the identity the maps out of values are the twisted arrows. -/
theorem exists_isIso_mapsFromRepresentables_id (B : SSet.{w + 1}) :
    ∃ θ : mapsFromRepresentables (𝟙 B) ⟶ edgewiseSubdivision.obj B,
      IsIso θ ∧ θ ≫ twistedDiagonal B = mapsFromRepresentables.proj (𝟙 B) := by
  have : IsIso (opFunctor.map (𝟙 B) ▷ B) := by
    rw [CategoryTheory.Functor.map_id, MonoidalCategory.id_whiskerRight]; infer_instance
  refine ⟨pullback.fst _ _, inferInstanceAs (IsIso (pullback.fst _ _)), ?_⟩
  refine (pullback.condition (f := twistedDiagonal B) (g := opFunctor.map (𝟙 B) ▷ B)).trans ?_
  refine (congrArg (_ ≫ ·) ?_).trans (Category.comp_id _)
  rw [CategoryTheory.Functor.map_id, MonoidalCategory.id_whiskerRight]

/-- Into an infinity-category the maps out of values form a left fibration. -/
theorem leftFibrations_mapsFromRepresentables [Quasicategory B] (u : C ⟶ B) :
    SSet.leftFibrations (mapsFromRepresentables.proj u) :=
  FurtherTheory.TwistedArrowUnique.leftFibrations_base u

/-- The maps out of the value of `u` at `c` are the twisted arrows of `B` with source `u c`. -/
theorem isPullback_mapsFromRepresentables_source (u : C ⟶ B) (c : C _⦋0⦌) {K : SSet.{w + 1}}
    (k : K ⟶ B) :
    IsPullback (pullback.fst (mapsFromRepresentables.proj u)
        (lift (SSet.const (opObjEquiv.symm c)) k) ≫ pullback.fst _ _) (pullback.snd _ _)
      (twistedDiagonal B) (lift (SSet.const (opObjEquiv.symm (u.app _ c))) k) := by
  have h := (IsPullback.of_hasPullback (mapsFromRepresentables.proj u)
    (lift (SSet.const (opObjEquiv.symm c)) k)).paste_horiz (isPullback_mapsFromRepresentables u)
  have e : lift (SSet.const (opObjEquiv.symm c)) k ≫ (opFunctor.map u ▷ B) =
      lift (SSet.const (opObjEquiv.symm (u.app _ c))) k := by
    rw [lift_whiskerRight, const_comp]
    rfl
  rwa [e] at h

/-- In an infinity-category the maps out of values over `(c, b)` are homotopy equivalent to the
mapping space from `u c` to `b`. -/
theorem exists_isHomotopyEquivalence_mapSpace_fibre [Quasicategory B] (u : C ⟶ B) (c : C _⦋0⦌)
    (b : B _⦋0⦌) :
    ∃ φ : B.mapSpace (u.app _ c) b ⟶ pullback (mapsFromRepresentables.proj u)
        (lift (SSet.const (opObjEquiv.symm c)) (SSet.const b) : Δ[0] ⟶ C.op ⊗ B),
      IsHomotopyEquivalence φ :=
  SatakeTheory.exists_isHomotopyEquivalence_mapSpace (isPullback_mapsFromRepresentables_source u c _)

/-- In an infinity-category the maps out of the value of `u` at `c` are equivalent over their
targets to the slice of the objects under `u c`. -/
theorem exists_isEquivalence_underObjects_fibre [Quasicategory B] (u : C ⟶ B) (c : C _⦋0⦌) :
    ∃ f : InfinityCat.underObjects (𝟙 B) (u.app _ c) ⟶ pullback (mapsFromRepresentables.proj u)
        (lift (SSet.const (opObjEquiv.symm c)) (𝟙 B)),
      f ≫ pullback.snd _ _ = InfinityCat.underObjects.base (𝟙 B) (u.app _ c) ∧
        InfinityCat.IsEquivalence f := by
  obtain ⟨x, hx, hxa⟩ := InfinityCat.underObjects.isStronglyInitial_id (u.app _ c)
  obtain ⟨f, hf, he, -⟩ := SatakeTheory.exists_isEquivalence_sourceFibre
    (isPullback_mapsFromRepresentables_source u c (𝟙 B))
    (InfinityCat.underObjects.leftFibrations_base (𝟙 B) _) hx hxa
  exact ⟨f, hf, he⟩

/-- For a functor `u` of infinity-categories the action on arrows is right cofinal. -/
theorem isRightCofinal_mapsFromRepresentables_ofArrows [Quasicategory C] [Quasicategory B]
    (u : C ⟶ B) : InfinityCat.IsRightCofinal (mapsFromRepresentables.ofArrows u) :=
  FurtherTheory.TwistedArrowUnique.isRightCofinal_ofArrows u _

/-- For a functor `F : 𝒜 ⥤ ℬ` of small categories the maps out of values are the nerve of the
category of elements of the functor `ℬ(F -, -) : 𝒜ᵒᵖ × ℬ ⥤ Type`, with the same sources and
targets. -/
theorem exists_iso_nerve_elements_mapsFromRepresentables {𝒜 ℬ : Type (w + 1)} [SmallCategory 𝒜]
    [SmallCategory ℬ] (F : 𝒜 ⥤ ℬ) :
    ∃ e : mapsFromRepresentables (nerveMap F) ≅
        nerve (F.op.prod (𝟭 ℬ) ⋙ Functor.hom ℬ).Elements,
      e.hom ≫ nerveMap (CategoryOfElements.π _ ⋙ CategoryTheory.Prod.fst _ _) ≫
          (nerveOppositeIso 𝒜).hom = mapsFromRepresentables.proj (nerveMap F) ≫ fst _ _ ∧
        e.hom ≫ nerveMap (CategoryOfElements.π _ ⋙ CategoryTheory.Prod.snd _ _) =
          mapsFromRepresentables.proj (nerveMap F) ≫ snd _ _ := by
  obtain ⟨t, ht₁, ht₂⟩ := exists_iso_nerve_elements_hom ℬ
  let β (𝒟 : Type (w + 1)) [SmallCategory 𝒟] : nerve (𝒟ᵒᵖ × ℬ) ≅ (nerve 𝒟).op ⊗ nerve ℬ :=
    InfinityCat.nerveProdIso 𝒟ᵒᵖ ℬ ≪≫ (nerveOppositeIso 𝒟 ⊗ᵢ Iso.refl _)
  have h : IsPullback (nerveMap (Functor.Elements.precomp (F.op.prod (𝟭 ℬ)) (Functor.hom ℬ)) ≫
      t.inv) (nerveMap (CategoryOfElements.π _) ≫ (β 𝒜).hom) (twistedDiagonal (nerve ℬ))
      (opFunctor.map (nerveMap F) ▷ nerve ℬ) := by
    refine IsPullback.of_iso (InfinityCat.isPullback_nerveMap_elements_precomp (F.op.prod (𝟭 ℬ))
      (Functor.hom ℬ)) (Iso.refl _) t.symm (β 𝒜) (β ℬ) (by simp) (by simp) ?_ rfl
    rw [← cancel_epi t.hom]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Iso.symm_hom, Iso.hom_inv_id_assoc, ← ht₁]
      rfl
    · rw [Iso.symm_hom, Iso.hom_inv_id_assoc, ← ht₂]
      rfl
  have hs := IsPullback.isoIsPullback_hom_snd _ _ (isPullback_mapsFromRepresentables (nerveMap F)) h
  exact ⟨_, congrArg (· ≫ fst _ _) hs, congrArg (· ≫ snd _ _) hs⟩

/-- In the interval no map leads from `1` to `0`, and one leads from `0` to `1`. -/
theorem mapsFromRepresentables_interval :
    (∃ s, (mapsFromRepresentables.proj (𝟙 (Δ[1] : SSet.{w + 1}))).app _ s =
        (opObjEquiv.symm (stdSimplex.obj₀Equiv.symm 0), stdSimplex.obj₀Equiv.symm 1)) ∧
      ¬ ∃ s, (mapsFromRepresentables.proj (𝟙 (Δ[1] : SSet.{w + 1}))).app _ s =
        (opObjEquiv.symm (stdSimplex.obj₀Equiv.symm 1), stdSimplex.obj₀Equiv.symm 0) := by
  rw [exists_mapsFromRepresentables_eq_iff, exists_mapsFromRepresentables_eq_iff]
  refine ⟨⟨Edge.mk (stdSimplex.edge 1 0 1 (Fin.zero_le _))
    (SSet.stdSimplex.ext _ _ fun k => by fin_cases k; rfl)
    (SSet.stdSimplex.ext _ _ fun k => by fin_cases k; rfl)⟩, fun ⟨e⟩ => ?_⟩
  have hm := (stdSimplex.objEquiv e.edge).toOrderHom.monotone (Fin.zero_le (1 : Fin 2))
  have h₀ := congrArg stdSimplex.obj₀Equiv e.src_eq
  have h₁ := congrArg stdSimplex.obj₀Equiv e.tgt_eq
  change (stdSimplex.objEquiv e.edge).toOrderHom 0 = 1 at h₀
  change (stdSimplex.objEquiv e.edge).toOrderHom 1 = 0 at h₁
  rw [h₀, h₁] at hm
  exact absurd hm (by decide)

end YonedaSanity

end InfinityFoundations
