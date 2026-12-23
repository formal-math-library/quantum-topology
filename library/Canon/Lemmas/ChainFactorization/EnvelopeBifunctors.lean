import Canon.Lemmas.ChainFactorization.ActiveArrowNerve
import Canon.Lemmas.ChainFactorization.SmashInert
import Canon.Lemmas.InfinityCat.InertDegenerate
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Free.PairTransport

/-!
# Functors of two variables on envelopes and bifunctors of ∞-operads

Every object of the symmetric monoidal envelope of an ∞-operad receives a coCartesian edge from an
object of the ∞-operad.  So a functor of two variables on two envelopes that is symmetric monoidal
in each is determined by its restriction to the two ∞-operads, and the restrictions are the
bifunctors of ∞-operads (Lurie, *Higher algebra*, 2.2.4.9 and 2.2.5.3).

## Main results

* `ChainFactorization.exists_funTensor_isEquivalence_operadAlgebras`: algebras over an ∞-operad.
* `ChainFactorization.exists_funBitensor_isEquivalence_bifunctors`: bifunctors of ∞-operads.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial SSet
  InfinityCat Opposite FieldTheoryResults.DefectTriple

noncomputable section

namespace ChainFactorization

namespace ActiveArrow

/-- The homotopy from the identities of the sources to the active arrows. -/
def fromIdentityMap : nerve ActiveArrow.{u} ⊗ Δ[1] ⟶ nerve ActiveArrow.{u} :=
  nerveHomotopy fromIdentity

/-- It starts at the identities of the sources. -/
theorem ι₀_fromIdentityMap : ι₀ ≫ fromIdentityMap.{u} = sourceMap ≫ identityMap :=
  ι₀_nerveHomotopy _

/-- It ends at the active arrows. -/
theorem ι₁_fromIdentityMap : ι₁ ≫ fromIdentityMap.{u} = 𝟙 _ :=
  ι₁_nerveHomotopy _

/-- It keeps the sources. -/
theorem fromIdentityMap_comp_sourceMap :
    fromIdentityMap.{u} ≫ sourceMap = fst _ _ ≫ sourceMap :=
  (nerveHomotopy_whiskerRight fromIdentity.{u} source).trans (nerveHomotopy_id source.{u})

/-- It is constant at identities. -/
theorem identityMap_comp_fromIdentityMap :
    identityMap.{u} ▷ Δ[1] ≫ fromIdentityMap = fst _ _ ≫ identityMap :=
  (nerveMap_whiskerRight_nerveHomotopy identity.{u} fromIdentity).trans
    (nerveHomotopy_id identity.{u})

end ActiveArrow

open ActiveArrow

/-- Every object of a fibre product of an ∞-operad with the active arrows receives a coCartesian
edge from an object with an identity. -/
theorem exists_split_envelope {O E : SSet.{u}} {p : O ⟶ NFin.{u}} {s : E ⟶ O}
    {t : E ⟶ nerve ActiveArrow.{u}} (sq : IsPullback s t p sourceMap) {j : O ⟶ E}
    (hs : j ≫ s = 𝟙 O) (ht : j ≫ t = p ≫ identityMap) [Quasicategory O] :
    ∃ H : E ⊗ Δ[1] ⟶ E, ι₀ ≫ H = s ≫ j ∧ ι₁ ≫ H = 𝟙 E ∧ fst O Δ[1] ≫ j = j ▷ Δ[1] ≫ H ∧
      ∀ x, IsCoCartesianEdge (t ≫ targetMap)
        (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ H)) := by
  have hw : (fst E Δ[1] ≫ s) ≫ p = (t ▷ Δ[1] ≫ fromIdentityMap) ≫ sourceMap := by
    rw [Category.assoc, Category.assoc, fromIdentityMap_comp_sourceMap, sq.w,
      whiskerRight_fst_assoc]
  have h₁ : sq.lift _ _ hw ≫ s = _ := sq.lift_fst _ _ _
  have h₂ : sq.lift _ _ hw ≫ t = _ := sq.lift_snd _ _ _
  refine ⟨sq.lift _ _ hw, sq.hom_ext ?_ ?_, sq.hom_ext ?_ ?_, sq.hom_ext ?_ ?_, fun x =>
    isCoCartesianEdge_of_isInertEdgeOver sq ?_⟩
  · rw [Category.assoc, h₁, ι₀_fst_assoc, Category.assoc, hs, Category.comp_id]
  · rw [Category.assoc, h₂, ι₀_comp_assoc, ι₀_fromIdentityMap, Category.assoc, ht, ← Category.assoc,
      ← sq.w, Category.assoc]
  · rw [Category.assoc, h₁, ι₁_fst_assoc, Category.id_comp]
  · rw [Category.assoc, h₂, ι₁_comp_assoc, ι₁_fromIdentityMap, Category.comp_id, Category.id_comp]
  · rw [Category.assoc, Category.assoc, h₁, hs, whiskerRight_fst_assoc, hs]
  · rw [Category.assoc, Category.assoc, h₂, ht, ← comp_whiskerRight_assoc, ht,
      comp_whiskerRight_assoc, identityMap_comp_fromIdentityMap, whiskerRight_fst_assoc]
  · refine (congrArg (IsInertEdgeOver p) ?_).mpr (isInertEdgeOver_σ_zero p (s.app _ x))
    rw [← SSet.yonedaEquiv_comp, Category.assoc, h₁, lift_fst_assoc, SSet.const_comp]
    exact congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ => O.map θ.op (s.app _ x)) (Subsingleton.elim _ _)

section Envelope

variable {O : SSet.{u}} (p : O ⟶ NFin.{u})

/-- The symmetric monoidal envelope of an ∞-operad `p : O ⟶ N(Fin_*)`. -/
abbrev envelope : SSet.{u} :=
  symmetricMonoidalEnvelope (p ≫ nfinIso.hom)

/-- The map of the symmetric monoidal envelope to the nerve of pointed finite sets. -/
abbrev envelope.proj : envelope p ⟶ NFin.{u} :=
  symmetricMonoidalEnvelope.proj (p ≫ nfinIso.hom) ≫ nfinIso.inv

/-- The inclusion of an ∞-operad in its symmetric monoidal envelope. -/
abbrev envelope.incl : O ⟶ envelope p :=
  symmetricMonoidalEnvelope.incl (p ≫ nfinIso.hom)

variable {p}

/-- **Every object of the symmetric monoidal envelope** of an ∞-operad receives a coCartesian edge
from an object of the ∞-operad, and an edge of the envelope is coCartesian exactly when its edge of
the ∞-operad is inert. -/
theorem exists_split_symmetricMonoidalEnvelope (hp : IsInfinityOperad p) :
    ∃ (σ : envelope p ⟶ O) (H : envelope p ⊗ Δ[1] ⟶ envelope p),
      ι₀ ≫ H = σ ≫ envelope.incl p ∧ ι₁ ≫ H = 𝟙 _ ∧
      fst O Δ[1] ≫ envelope.incl p = envelope.incl p ▷ Δ[1] ≫ H ∧
      envelope.incl p ≫ σ = 𝟙 O ∧ envelope.incl p ≫ envelope.proj p = p ∧
      (∀ x, IsCoCartesianEdge (envelope.proj p)
        (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ H))) ∧
      ∀ e, IsCoCartesianEdge (envelope.proj p) e ↔ IsInertEdgeOver p (σ.app _ e) := by
  have := hp.1
  obtain ⟨t, sq, hr, ht⟩ := exists_isPullback_symmetricMonoidalEnvelope p
  have hs : envelope.incl p ≫ pullback.fst _ _ = 𝟙 O := pullback.lift_fst _ _ _
  have hp' : envelope.incl p ≫ t ≫ targetMap = p := (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ targetMap) ht).trans ((Category.assoc _ _ _).trans (Category.comp_id p)))
  obtain ⟨H, h₀, h₁, hj, hH⟩ := exists_split_envelope sq hs ht
  rw [envelope.proj, ← hr]
  exact ⟨_, H, h₀, h₁, hj, hs, hp', hH, isCoCartesianEdge_envelope_iff sq hp⟩

end Envelope

variable {O O' V : SSet.{u}} {p : O ⟶ NFin.{u}} {p' : O' ⟶ NFin.{u}} {q : V ⟶ NFin.{u}}

/-- **Algebras over an ∞-operad are the symmetric monoidal functors on its envelope**: restriction
to the ∞-operad is an equivalence (Lurie, *Higher algebra*, 2.2.4.9). -/
theorem exists_funTensor_isEquivalence_operadAlgebras (hp : IsInfinityOperad p)
    (hq : IsCoCartesianFibration q) :
    ∃ i : (FunTensor (envelope.proj p) q : SSet.{u}) ⟶ (operadAlgebras p q : SSet.{u}),
      i ≫ (operadAlgebras p q).ι =
          (FunTensor (envelope.proj p) q).ι ≫ (MonoidalClosed.pre (envelope.incl p)).app V ∧
        IsEquivalence i := by
  obtain ⟨σ, H, h₀, h₁, hj, hσ, hr, hH, hc⟩ := exists_split_symmetricMonoidalEnvelope hp
  generalize envelope.proj p = r at hr hH hc ⊢
  generalize envelope.incl p = j at h₀ hj hσ hr ⊢
  have hσ' : ∀ e : O _⦋1⦌, σ.app _ (j.app _ e) = e := fun e =>
    congrArg (fun f => f.app (op ⦋1⦌) e) hσ
  have : Mono j := SplitMono.mono ⟨σ, hσ⟩
  have h := exists_fullSections_transport hq r (IsSymMonFunctor r q) h₀ h₁ hj (IsOperadMap p q)
    (fun f _ hf => ⟨by rw [Category.assoc, hf.1, hr], fun e he => ⟨?_, hf.2 _ ((hc _).2
      ((congrArg (IsInertEdgeOver p) (hσ' e)).mpr he))⟩⟩)
    (fun f _ hf w => by
      rw [← Category.assoc, SSet.yonedaEquiv_comp]
      exact hf.2 _ (hH w))
    (fun g _ _ w => ?_) (fun g L _ hg hL₀ hL hLc => ⟨?_, fun e he => ?_⟩)
  · rwa [hr] at h
  · refine (congrArg (fun φ : O ⟶ NFin.{u} => NFin.IsInertEdge (φ.app _ e))
      (?_ : (j ≫ f) ≫ q = p)).mpr he.1
    rw [Category.assoc, hf.1, hr]
  · refine (congrArg (IsCoCartesianEdge q) ?_).mpr (isCoCartesianEdge_σ hq.1 (g.app _ w))
    rw [lift_fst_assoc, SSet.const_comp]
    exact congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ => V.map θ.op (g.app _ w)) (Subsingleton.elim _ _)
  · rw [Category.assoc, hL, ← Category.assoc, h₁, Category.id_comp]
  · refine isCoCartesianEdge_app_end hq.1 L e ?_ hLc
    rw [hL₀]
    exact (hg.2 _ ((hc e).1 he)).2

/-- Restriction of functors of two variables to two parts towards which every object splits. -/
theorem exists_funBitensor_isEquivalence_of_split {E E' : SSet.{u}} {r : E ⟶ NFin.{u}}
    {r' : E' ⟶ NFin.{u}} {j : O ⟶ E} {j' : O' ⟶ E'} {σ : E ⟶ O} {σ' : E' ⟶ O'}
    {H : E ⊗ Δ[1] ⟶ E} {H' : E' ⊗ Δ[1] ⟶ E'} (hq : IsCoCartesianFibration q)
    (h₀ : ι₀ ≫ H = σ ≫ j) (h₀' : ι₀ ≫ H' = σ' ≫ j') (h₁ : ι₁ ≫ H = 𝟙 E) (h₁' : ι₁ ≫ H' = 𝟙 E')
    (hj : fst O Δ[1] ≫ j = j ▷ Δ[1] ≫ H) (hj' : fst O' Δ[1] ≫ j' = j' ▷ Δ[1] ≫ H')
    (hσ : j ≫ σ = 𝟙 O) (hσ' : j' ≫ σ' = 𝟙 O') (hp : j ≫ r = p) (hp' : j' ≫ r' = p')
    (hH : ∀ x, IsCoCartesianEdge r (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ H)))
    (hH' : ∀ x, IsCoCartesianEdge r' (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ H')))
    (hc : ∀ e, IsCoCartesianEdge r e ↔ IsInertEdgeOver p (σ.app _ e))
    (hc' : ∀ e, IsCoCartesianEdge r' e ↔ IsInertEdgeOver p' (σ'.app _ e)) :
    ∃ i : (FunBitensor r r' q : SSet.{u}) ⟶
        (fibre ((ihom (O ⊗ O')).map q) (homVertexEquiv _ NFin.{u} (smashProj p p')) ⊓
          InfinityCat.fullSubcomplex _ {x | ∀ (e : O _⦋1⦌) (e' : O' _⦋1⦌),
            IsInertEdgeOver p e → IsInertEdgeOver p' e' →
              IsInertEdgeOver q (((homVertexEquiv _ V).symm x).app _ (e, e'))} :
          ((ihom (O ⊗ O')).obj V).Subcomplex),
      i ≫ Subfunctor.ι _ = Subfunctor.ι _ ≫ (MonoidalClosed.pre (j ⊗ₘ j')).app V ∧
        IsEquivalence i := by
  have hpp : (j ⊗ₘ j') ≫ smashProj r r' = smashProj p p' := by
    rw [smashProj, smashProj, tensorHom_comp_tensorHom_assoc, hp, hp']
  have : Mono (j ⊗ₘ j') := SplitMono.mono
    ⟨σ ⊗ₘ σ', by rw [tensorHom_comp_tensorHom, hσ, hσ', id_tensorHom_id]⟩
  rw [← hpp]
  refine exists_fullSections_transport hq (smashProj r r')
    (fun f => ∀ e e', IsCoCartesianEdge r e → IsCoCartesianEdge r' e' →
      IsCoCartesianEdge q (f.app _ (e, e'))) (σ := σ ⊗ₘ σ')
    (H := lift (fst _ E' ▷ Δ[1] ≫ H) (snd _ E' ▷ Δ[1] ≫ H')) (H₁ := fst _ _) ?_ ?_ ?_
    (fun g => ∀ e e', IsInertEdgeOver p e → IsInertEdgeOver p' e' →
      IsInertEdgeOver q (g.app _ (e, e'))) (fun f hf hfc e e' he he' => ?_) (fun f hf hfc w => ?_)
    (fun g _ _ w => ?_) (fun g L _ hgc hL₀ _ hL e e' he he' => ?_)
  · rw [tensorHom_comp_tensorHom, comp_lift, ι₀_comp_assoc, ι₀_comp_assoc, h₀, h₀']
    rfl
  · rw [comp_lift, ι₁_comp_assoc, ι₁_comp_assoc, h₁, h₁', Category.comp_id, Category.comp_id]
    exact lift_fst_snd
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, tensorHom_fst, Category.assoc, lift_fst, ← comp_whiskerRight_assoc,
        tensorHom_fst, comp_whiskerRight_assoc, ← hj, whiskerRight_fst_assoc]
    · rw [Category.assoc, tensorHom_snd, Category.assoc, lift_snd, ← comp_whiskerRight_assoc,
        tensorHom_snd, comp_whiskerRight_assoc, ← hj', whiskerRight_fst_assoc]
  · have hi : ∀ {P P' : SSet.{u}} {a : P ⟶ P'} {b : P' ⟶ P} (_ : a ≫ b = 𝟙 P) (x : P _⦋1⦌),
        b.app _ (a.app _ x) = x := fun h x => congrArg (fun f => f.app (op ⦋1⦌) x) h
    have hje : IsCoCartesianEdge r (j.app _ e) :=
      (hc _).2 ((congrArg (IsInertEdgeOver p) (hi hσ e)).mpr he)
    have hje' : IsCoCartesianEdge r' (j'.app _ e') :=
      (hc' _).2 ((congrArg (IsInertEdgeOver p') (hi hσ' e')).mpr he')
    refine ⟨?_, hfc _ _ hje hje'⟩
    refine (congrArg (fun φ : O ⊗ O' ⟶ NFin.{u} => NFin.IsInertEdge (φ.app _ (e, e')))
      (?_ : ((j ⊗ₘ j') ≫ f) ≫ q = smashProj p p')).mpr (isInertEdge_smashProj p p' he.1 he'.1)
    rw [Category.assoc, hf, hpp]
  · obtain ⟨x, x'⟩ := w
    have hw : lift (SSet.const ((x, x') : (E ⊗ E' : SSet.{u}) _⦋0⦌)) (𝟙 Δ[1]) ≫
        lift (fst _ E' ▷ Δ[1] ≫ H) (snd _ E' ▷ Δ[1] ≫ H') =
          lift (lift (SSet.const x) (𝟙 _) ≫ H) (lift (SSet.const x') (𝟙 _) ≫ H') := by
      ext n t <;> rfl
    rw [← Category.assoc, hw, SSet.yonedaEquiv_comp]
    exact hfc _ _ (hH x) (hH' x')
  · refine (congrArg (IsCoCartesianEdge q) ?_).mpr (isCoCartesianEdge_σ hq.1 (g.app _ w))
    rw [lift_fst_assoc, SSet.const_comp]
    exact congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ => V.map θ.op (g.app _ w)) (Subsingleton.elim _ _)
  · refine isCoCartesianEdge_app_end hq.1 L (e, e') ?_ hL
    rw [hL₀]
    exact (hgc _ _ ((hc e).1 he) ((hc' e').1 he')).2

/-- **Functors symmetric monoidal in each variable are the bifunctors of ∞-operads.**  Let `O` and
`O'` be ∞-operads and `V` a symmetric monoidal ∞-category.  Restriction to `O` and `O'` is an
equivalence from the functors of two variables on the symmetric monoidal envelopes of `O` and `O'`
that are symmetric monoidal in each, `FunBitensor`, to the bifunctors of ∞-operads from `O` and `O'`
to `V`: the functors of two variables over the smash product that send each pair of inert edges to
an inert edge (Lurie, *Higher algebra*, 2.2.5.3). -/
theorem exists_funBitensor_isEquivalence_bifunctors (hp : IsInfinityOperad p)
    (hp' : IsInfinityOperad p') (hq : IsCoCartesianFibration q) :
    ∃ i : (FunBitensor (envelope.proj p) (envelope.proj p') q : SSet.{u}) ⟶
        (fibre ((ihom (O ⊗ O')).map q) (homVertexEquiv _ NFin.{u} (smashProj p p')) ⊓
          InfinityCat.fullSubcomplex _ {x | ∀ (e : O _⦋1⦌) (e' : O' _⦋1⦌),
            IsInertEdgeOver p e → IsInertEdgeOver p' e' →
              IsInertEdgeOver q (((homVertexEquiv _ V).symm x).app _ (e, e'))} :
          ((ihom (O ⊗ O')).obj V).Subcomplex),
      i ≫ Subfunctor.ι _ =
          Subfunctor.ι _ ≫ (MonoidalClosed.pre (envelope.incl p ⊗ₘ envelope.incl p')).app V ∧
        IsEquivalence i := by
  obtain ⟨σ, H, h₀, h₁, hj, hσ, hr, hH, hc⟩ := exists_split_symmetricMonoidalEnvelope hp
  obtain ⟨σ', H', h₀', h₁', hj', hσ', hr', hH', hc'⟩ := exists_split_symmetricMonoidalEnvelope hp'
  exact exists_funBitensor_isEquivalence_of_split hq h₀ h₀' h₁ h₁' hj hj' hσ hσ' hr hr' hH hH'
    hc hc'

end ChainFactorization

end
