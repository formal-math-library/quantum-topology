import Canon.Lemmas.DerivedGeometry.AffineDescent.LocallyInitial
import Canon.Lemmas.DerivedGeometry.AffineDescent.TupleCopowers
import Canon.Lemmas.DerivedGeometry.LeftFibrationInitial
import Canon.Lemmas.InfinityCat.PullbackCoproductClasses

/-!
# An apex over an affine is initial

Let `T` be a left fibration with étale descent over the affine `L`, `x ⟶ b` an étale covering and
`U` the base change of `T` to the slice under `b`, corepresented by `u₀`.  A vertex `t` of `T` with
an arrow to the image of `u₀` is strongly initial if that image is the coproduct of `b` and `t`
in `L`: the base change of the slice under `t` to `U` is then a trivial fibration, so the arrows
out of `t` to the points under `b` are contractible, which is enough by descent.

## Main results

* `DerivedGeometry.AffineDescent.isStronglyInitial_of_coproduct`: the criterion.
-/

universe u

open CategoryTheory CategoryTheory.Limits SSet Simplicial Opposite InfinityCat
open InfinityCat.LeftLocalization hiding edgeClass

noncomputable section

namespace DerivedGeometry.AffineDescent

/-- Bijectivity of composing with a pair of maps is unchanged by composing one of them with an
isomorphism. -/
theorem bijective_pair_comp_of_isIso {D : Type*} [Category D] {A B B' P Z : D} {a : A ⟶ P}
    {b : B ⟶ P} (i : B' ⟶ B) [IsIso i]
    (h : Function.Bijective fun s : P ⟶ Z => (a ≫ s, b ≫ s)) :
    Function.Bijective fun s : P ⟶ Z => (a ≫ s, (i ≫ b) ≫ s) := by
  have hi : Function.Bijective fun f : B ⟶ Z => i ≫ f :=
    ⟨fun _ _ e => (cancel_epi i).1 e, fun f => ⟨inv i ≫ f, IsIso.hom_inv_id_assoc i f⟩⟩
  simpa only [Category.assoc, Function.comp_def, Prod.map, id] using
    (Function.bijective_id.prodMap hi).comp h

/-- The image of a class moved along equalities of its ends. -/
theorem imageClass_comp_eqToHom_of_eq {X B : SSet.{u}} (q : X ⟶ B) {x x' y y' : X _⦋0⦌}
    {z : B _⦋0⦌} (hx : x = x') (hy : y = y') {α : hoObj x ⟶ hoObj y} {a : hoObj x' ⟶ hoObj y'}
    (h : α ≫ eqToHom (congrArg hoObj hy) = eqToHom (congrArg hoObj hx) ≫ a)
    (H : q.app _ y' = z) :
    imageClass q α ≫ eqToHom (congrArg hoObj ((congrArg (q.app _) hy).trans H)) =
      eqToHom (congrArg (fun w => hoObj (q.app _ w)) hx) ≫
        imageClass q a ≫ eqToHom (congrArg hoObj H) := by
  subst hx hy
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at h ⊢
  rw [h]

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- **An apex is initial.**  A vertex of a left fibration with étale descent over an affine is
strongly initial if it has an arrow to the image of the initial vertex of the base change to an
étale covering which makes that image the coproduct with the covering. -/
theorem isStronglyInitial_of_coproduct (hT : InfinityCat.IsEquivalence (toAnimated k))
    {T L : SSet.{u + 1}} {p : T ⟶ L} {r : L ⟶ animatedAlgebras k} (hp : leftFibrations p)
    (hr : leftFibrations r) (hTd : HasEtaleDescent (Over.mk (p ≫ r))) {x : L _⦋0⦌}
    (hx : IsStronglyInitial x) {b : L _⦋0⦌} (e : SSet.Edge x b)
    (he : r.app _ e.edge ∈ etaleCoverings k)
    (hb : IsAffineMorphism (altSlice.forget (SSet.const b : Δ[0] ⟶ L))) {u₀ : (cover p b) _⦋0⦌}
    (hu₀ : IsStronglyInitial u₀) {t : T _⦋0⦌}
    (a : hoObj t ⟶ hoObj ((coverMap p b).app _ u₀))
    (k₁ : hoObj (altSlice.coconeVertexOf (SSet.const b) b (comp_const _ _) (comp_const _ _) :
        (altSlice (SSet.const b : (Δ[0] : SSet.{u + 1}) ⟶ L)) _⦋0⦌) ⟶
      hoObj ((pullback.fst _ p).app _ u₀))
    (H : p.app _ ((coverMap p b).app _ u₀) =
      (altSlice.forget (SSet.const b : Δ[0] ⟶ L)).app _ ((pullback.fst _ p).app _ u₀))
    (huniv : ∀ w, Function.Bijective
      fun s : hoObj ((altSlice.forget (SSet.const b : Δ[0] ⟶ L)).app _
          ((pullback.fst _ p).app _ u₀)) ⟶ w =>
        (imageClass (altSlice.forget (SSet.const b : Δ[0] ⟶ L)) k₁ ≫ s,
          (imageClass p a ≫ eqToHom (congrArg hoObj H)) ≫ s)) :
    IsStronglyInitial t := by
  have := animatedAlgebras.quasicategory k
  have := hr.innerFibration
  have : Quasicategory L := quasicategory_of_innerFibration r
  have := hp.innerFibration
  have : Quasicategory T := quasicategory_of_innerFibration p
  let σb := altSlice.forget (SSet.const b : Δ[0] ⟶ L)
  let σ := altSlice.forget (SSet.const t : Δ[0] ⟶ T)
  have hσb : leftFibrations σb := altSlice.leftFibrations_forget _
  have hσ : leftFibrations σ := altSlice.leftFibrations_forget _
  have hσp : leftFibrations (σ ≫ p) :=
    MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hσ hp
  have := hσb.innerFibration
  have : Quasicategory (altSlice (SSet.const b : (Δ[0] : SSet.{u + 1}) ⟶ L)) :=
    quasicategory_of_innerFibration σb
  have := hσ.innerFibration
  have : Quasicategory (altSlice (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ T)) :=
    quasicategory_of_innerFibration σ
  have hid := HomInitial.isStronglyInitial_identity t
  -- the arrow as a point of the slice under `t`
  obtain ⟨v, hv, k₂, hk₂⟩ := exists_hom_lift hσ
    (altSlice.coconeVertexOf (SSet.const t) t (comp_const _ _) (comp_const _ _))
    (eqToHom (congrArg hoObj (SSet.yonedaEquiv_const t)) ≫ a)
  obtain ⟨w, hw₁, hw₂⟩ := exists_pullback_app (r₁ := σb) (r₂ := σ ≫ p)
    ((pullback.fst σb p).app _ u₀) v (H.symm.trans (congrArg (p.app _) hv.symm))
  -- it gives the initial point of the base change of the slice
  have hw : IsStronglyInitial w := by
    have key : ∀ a₁ a₂, (pullback.fst σb (σ ≫ p)).app _ w = a₁ →
        (pullback.snd σb (σ ≫ p)).app _ w = a₂ →
        ∀ (c₁ : hoObj
            (altSlice.coconeVertexOf (SSet.const b) b (comp_const _ _) (comp_const _ _) :
            (altSlice (SSet.const b : (Δ[0] : SSet.{u + 1}) ⟶ L)) _⦋0⦌) ⟶ hoObj a₁)
          (c₂ : hoObj
            (altSlice.coconeVertexOf (SSet.const t) t (comp_const _ _) (comp_const _ _) :
            (altSlice (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ T)) _⦋0⦌) ⟶ hoObj a₂)
          (H' : (σ ≫ p).app _ a₂ = σb.app _ a₁),
        (∀ z, Function.Bijective fun s : hoObj (σb.app _ a₁) ⟶ z =>
          (imageClass σb c₁ ≫ s,
            (imageClass (σ ≫ p) c₂ ≫ eqToHom (congrArg hoObj H')) ≫ s)) →
        IsStronglyInitial w := by
      rintro _ _ rfl rfl c₁ c₂ H' hc
      obtain ⟨w₀, hw₀⟩ := hb.exists_isStronglyInitial_pullback hσp hid
      exact isStronglyInitial_of_isPullback_of_bijective (IsPullback.of_hasPullback σb (σ ≫ p))
        hσb hσp (HomInitial.isStronglyInitial_identity b) hid
        ((exists_isStronglyInitial_iff_of_iso (pullbackSymmetry (σ ≫ p) σb)).1
          ⟨w₀, hw₀⟩)
        c₁ c₂ H' hc
    refine key _ _ hw₁ hw₂ k₁ k₂ ((congrArg (p.app _) hv).trans H) fun z => ?_
    have e₂ := (congrArg (· ≫ eqToHom (congrArg hoObj ((congrArg (p.app _) hv).trans H)))
      (imageClass_imageClass σ p k₂).symm).trans
        (imageClass_comp_eqToHom_of_eq p (SSet.yonedaEquiv_const t) hv hk₂ H)
    have := bijective_pair_comp_of_isIso
      (eqToHom (congrArg (fun y => hoObj (p.app _ y)) (SSet.yonedaEquiv_const t))) (huniv z)
    rw [← e₂] at this
    exact this
  -- so the base change of the slice to the covering is a trivial fibration
  let Φ : pullback σb (σ ≫ p) ⟶ cover p b :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ σ)
      (pullback.condition.trans (Category.assoc _ _ _).symm)
  have Φ₁ : Φ ≫ pullback.fst σb p = pullback.fst σb (σ ≫ p) := pullback.lift_fst _ _ _
  have Φ₂ : pullback.snd σb (σ ≫ p) ≫ σ = Φ ≫ coverMap p b := (pullback.lift_snd _ _ _).symm
  have sq : IsPullback (pullback.snd σb (σ ≫ p)) Φ σ (coverMap p b) :=
    IsPullback.of_bot (Φ₁.symm ▸ (IsPullback.of_hasPullback σb (σ ≫ p)).flip) Φ₂
      (IsPullback.of_hasPullback σb p).flip
  have hΦ : trivialFibrations Φ := by
    refine trivialFibrations_of_isStronglyInitial
      (MorphismProperty.of_isPullback (P := leftHornInclusions.{u + 1}.rlp) sq hσ) hw ?_
    convert hu₀ using 1
    refine pullback_app_ext
      ((congrArg (fun f : pullback σb (σ ≫ p) ⟶ _ => f.app _ w) Φ₁).trans hw₁)
      ((congrArg (fun f : pullback σb (σ ≫ p) ⟶ T => f.app _ w) Φ₂.symm).trans ?_)
    exact (congrArg (σ.app _) hw₂).trans hv
  refine isStronglyInitial_of_locally hT hr hx hp hTd e he fun y ⟨ε⟩ => ?_
  obtain ⟨z, hz, -⟩ := exists_hom_lift hσb
    (altSlice.coconeVertexOf (SSet.const b) b (comp_const _ _) (comp_const _ _))
    (eqToHom (congrArg hoObj (SSet.yonedaEquiv_const b)) ≫ edgeClass ε)
  obtain ⟨c, -, hc⟩ := exists_pullback_app (r₁ := σb) (r₂ := p) z y hz
  have h : IsPullback
      (pullback.fst Φ (SSet.const c : Δ[0] ⟶ cover p b) ≫ pullback.snd σb (σ ≫ p))
      (pullback.snd Φ (SSet.const c : Δ[0] ⟶ cover p b)) σ (SSet.const y : Δ[0] ⟶ T) := by
    have h' := (IsPullback.of_hasPullback Φ (SSet.const c : Δ[0] ⟶ cover p b)).paste_horiz sq
    rwa [SSet.const_comp, show (coverMap p b).app _ c = y from hc] at h'
  rw [← h.isoPullback_inv_snd]
  exact MorphismProperty.comp_mem (MorphismProperty.monomorphisms SSet.{u + 1}).rlp _ _
    (MorphismProperty.rlp_of_isIso _ _)
    (MorphismProperty.pullback_snd (P := (MorphismProperty.monomorphisms SSet.{u + 1}).rlp) _ _ hΦ)

end DerivedGeometry.AffineDescent

end
