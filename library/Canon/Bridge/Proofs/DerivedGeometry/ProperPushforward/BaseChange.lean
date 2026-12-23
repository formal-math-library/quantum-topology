import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.Amplitude
import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.Approximation
import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.Coherence
import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.Exchange
import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.Extension
import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.LeftExact
import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.SchemeFibreProduct
import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.SchemeInputs
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.DerivedGeometry.ProperPushforward.LiftedSquare
import Canon.Lemmas.DerivedGeometry.PullbackHomotopyInvertible

/-!
# Base change for ind-coherent sheaves

Let `g` and `f` be proper maps of schemes almost of finite type.  By base change of quasi-coherent
sheaves, and as the pullback of a coherent sheaf is approximated by coherent ones, maps between
pushforwards of coherent sheaves have factorisations, uniquely up to steps.  The isomorphism between
the composite pushforwards of ind-coherent sheaves restricts to that of coherent sheaves, since both
lie over that of quasi-coherent sheaves and maps between bounded below ind-coherent sheaves are maps
of quasi-coherent sheaves.  So its exchange map is invertible.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.4, 5.2.2.

## Main results

* `DerivedGeometry.Prestack.unique_factorisation_pushforward`: the factorisations.
* `DerivedGeometry.Prestack.IsPushforwardTransformation.isExchangeEquivalence`: base change.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Filter
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat

/-- A homotopy whose ends land in a full subcategory restricts to it. -/
theorem exists_lift_homotopy_fullSubcomplex {A B : SSet.{u}} {P : Set (B _⦋0⦌)}
    {t : A ⊗ Δ[1] ⟶ B} {a₀ a₁ : A ⟶ (fullSubcomplex B P : SSet.{u})}
    (h₀ : ι₀ ≫ t = a₀ ≫ (fullSubcomplex B P).ι) (h₁ : ι₁ ≫ t = a₁ ≫ (fullSubcomplex B P).ι) :
    ∃ t' : A ⊗ Δ[1] ⟶ (fullSubcomplex B P : SSet.{u}), t' ≫ (fullSubcomplex B P).ι = t ∧
      ι₀ ≫ t' = a₀ ∧ ι₁ ≫ t' = a₁ := by
  have hv : Subcomplex.range t ≤ fullSubcomplex B P := by
    refine range_le_fullSubcomplex _ ?_
    rintro ⟨S, i⟩
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective i
    fin_cases i
    · exact (congrArg (· ∈ P)
        (ConcreteCategory.congr_hom (NatTrans.congr_app h₀ (op ⦋0⦌)) S)).mpr
          ((vertex_mem_fullSubcomplex_iff _).1 (a₀.app _ S).2)
    · exact (congrArg (· ∈ P)
        (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ (op ⦋0⦌)) S)).mpr
          ((vertex_mem_fullSubcomplex_iff _).1 (a₁.app _ S).2)
  refine ⟨Subcomplex.lift t hv, Subcomplex.lift_ι _ _, ?_, ?_⟩ <;>
    rw [← cancel_mono (fullSubcomplex B P).ι, Category.assoc, Subcomplex.lift_ι] <;> assumption

end InfinityCat

namespace DerivedGeometry.Prestack

open InfinityCat ProperPushforward

variable {k : Type u} [Field k] [CharZero k] {X Y Y' : Prestack k} {g : Y' ⟶ Y} {f : X ⟶ Y}
  {hIX : SSet.Quasicategory (indCoherentSheaves X : SSet.{u + 1})}
  {hIY : SSet.Quasicategory (indCoherentSheaves Y : SSet.{u + 1})}
  {hIY' : SSet.Quasicategory (indCoherentSheaves Y' : SSet.{u + 1})}
  {hIP : SSet.Quasicategory (indCoherentSheaves (fibreProduct g f) : SSet.{u + 1})}
  {jX : coherentSheaves X ⟶ (indCoherentSheaves X : SSet.{u + 1})}
  {jY : coherentSheaves Y ⟶ (indCoherentSheaves Y : SSet.{u + 1})}
  {jY' : coherentSheaves Y' ⟶ (indCoherentSheaves Y' : SSet.{u + 1})}
  {jP : coherentSheaves (fibreProduct g f) ⟶
    (indCoherentSheaves (fibreProduct g f) : SSet.{u + 1})}

/-- On coherent sheaves the functor to quasi-coherent sheaves is the inclusion, on homotopy
categories. -/
theorem IsIndExtension.nonempty_iso {Z : Prestack k}
    {j : coherentSheaves Z ⟶ (indCoherentSheaves Z : SSet.{u + 1})}
    {Ψ : (indCoherentSheaves Z : SSet.{u + 1}) ⟶ (QCoh Z : SSet.{u + 1})}
    (h : IsIndExtension j Ψ) :
    Nonempty ((hoFunctor.map j).toFunctor ⋙ (hoFunctor.map Ψ).toFunctor ≅
      (hoFunctor.map (coherentSheavesIncl Z)).toFunctor) := by
  have := h.1.fst
  have := quasicategory_qcoh Z
  obtain ⟨e⟩ := h.2.2.nonempty_iso_hoFunctor
  exact ⟨eqToIso (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)).symm ≪≫ e⟩

/-- Pushforward of ind-coherent sheaves is identified on coherent ones with that of coherent
sheaves, compatibly with the functors to quasi-coherent sheaves. -/
theorem exists_iso_coherentRestriction
    {ΨX : (indCoherentSheaves X : SSet.{u + 1}) ⟶ (QCoh X : SSet.{u + 1})}
    {ΨY : (indCoherentSheaves Y : SSet.{u + 1}) ⟶ (QCoh Y : SSet.{u + 1})}
    (hX : IsSchemeAlmostFiniteType X) (hY : IsSchemeAlmostFiniteType Y)
    (hΨX : IsIndExtension jX ΨX) (hΨY : IsIndExtension jY ΨY)
    {F : (indCoherentSheaves X : SSet.{u + 1}) ⟶ (indCoherentSheaves Y : SSet.{u + 1})}
    (hF : IsContinuousLeftExact ΨX ΨY F) {G : (QCoh X : SSet.{u + 1}) ⟶ (QCoh Y : SSet.{u + 1})}
    {fc : coherentSheaves X ⟶ coherentSheaves Y}
    (ψX : (hoFunctor.map jX).toFunctor ⋙ (hoFunctor.map ΨX).toFunctor ≅
      (hoFunctor.map (coherentSheavesIncl X)).toFunctor)
    (ψY : (hoFunctor.map jY).toFunctor ⋙ (hoFunctor.map ΨY).toFunctor ≅
      (hoFunctor.map (coherentSheavesIncl Y)).toFunctor)
    (θ : (hoFunctor.map ΨX).toFunctor ⋙ (hoFunctor.map G).toFunctor ≅
      (hoFunctor.map F).toFunctor ⋙ (hoFunctor.map ΨY).toFunctor)
    (r : (hoFunctor.map (coherentSheavesIncl X)).toFunctor ⋙ (hoFunctor.map G).toFunctor ≅
      (hoFunctor.map fc).toFunctor ⋙ (hoFunctor.map (coherentSheavesIncl Y)).toFunctor) :
    ∃ e : (hoFunctor.map jX).toFunctor ⋙ (hoFunctor.map F).toFunctor ≅
        (hoFunctor.map fc).toFunctor ⋙ (hoFunctor.map jY).toFunctor,
      ∀ a, (hoFunctor.map ΨY).toFunctor.map (e.hom.app a) =
        θ.inv.app ((hoFunctor.map jX).toFunctor.obj a) ≫
          (hoFunctor.map G).toFunctor.map (ψX.hom.app a) ≫ r.hom.app a ≫
            ψY.inv.app ((hoFunctor.map fc).toFunctor.obj a) :=
  exists_lift_iso ψX ψY θ r (K := fun y => y.as.as ∈ boundedBelow ΨY)
    (fun x _ hy => hΨY.bijective_map hY hy x.as.as)
    (fun a => hF.app_mem_boundedBelow hX hY (hΨX.app_mem_boundedBelow hX a.as.as))
    fun a => hΨY.app_mem_boundedBelow hY (fc.app _ a.as.as)

section Factorisation

variable {hCX : SSet.Quasicategory (coherentSheaves X)}
  {hCY : SSet.Quasicategory (coherentSheaves Y)}
  {hCY' : SSet.Quasicategory (coherentSheaves Y')}
  {hCP : SSet.Quasicategory (coherentSheaves (fibreProduct g f))}
  {fqc : (⟨(QCoh X : SSet.{u + 1}), quasicategory_qcoh X⟩ : SSet.QCat.{u + 1}) ⟶
    ⟨(QCoh Y : SSet.{u + 1}), quasicategory_qcoh Y⟩}
  {gqc : (⟨(QCoh Y' : SSet.{u + 1}), quasicategory_qcoh Y'⟩ : SSet.QCat.{u + 1}) ⟶
    ⟨(QCoh Y : SSet.{u + 1}), quasicategory_qcoh Y⟩}
  {pqc : (⟨(QCoh (fibreProduct g f) : SSet.{u + 1}), quasicategory_qcoh _⟩ : SSet.QCat.{u + 1}) ⟶
    ⟨(QCoh Y' : SSet.{u + 1}), quasicategory_qcoh Y'⟩}
  {qqc : (⟨(QCoh (fibreProduct g f) : SSet.{u + 1}), quasicategory_qcoh _⟩ : SSet.QCat.{u + 1}) ⟶
    ⟨(QCoh X : SSet.{u + 1}), quasicategory_qcoh X⟩}
  {adjf : InfinityCat.Adjunction (qcohPullback f) fqc}
  {adjg : InfinityCat.Adjunction (qcohPullback g) gqc}
  {adjp : InfinityCat.Adjunction (qcohPullback (fibreProduct.fst g f)) pqc}
  {adjq : InfinityCat.Adjunction (qcohPullback (fibreProduct.snd g f)) qqc}
  {γ : (QCoh X : SSet.{u + 1}) ⊗ Δ[1] ⟶ (QCoh Y' : SSet.{u + 1})}
  {β : (QCoh (fibreProduct g f) : SSet.{u + 1}) ⊗ Δ[1] ⟶ (QCoh Y : SSet.{u + 1})}
  {βc : coherentSheaves (fibreProduct g f) ⊗ Δ[1] ⟶ coherentSheaves Y}
  {fc : (⟨_, hCX⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hCY⟩}
  {gc : (⟨_, hCY'⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hCY⟩}
  {pc : (⟨_, hCP⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hCY'⟩}
  {qc : (⟨_, hCP⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hCX⟩}

/-- **Maps between pushforwards of coherent sheaves have factorisations**, uniquely up to steps, by
base change of quasi-coherent sheaves. -/
theorem unique_factorisation_pushforward (hX : IsSchemeAlmostFiniteType X)
    (hY : IsSchemeAlmostFiniteType Y) (hY' : IsSchemeAlmostFiniteType Y')
    (hP : IsSchemeAlmostFiniteType (fibreProduct g f))
    (hγ : IsExchangeMap adjf adjp (qcohPullback g) (qcohPullback (fibreProduct.snd g f))
      (fibreProduct.pullbackTransformation g f) γ)
    (hβ : IsExchangeMap adjq adjg fqc pqc γ β) (hβi : IsInvertibleTransformation β)
    (hfc : fc ≫ ObjectProperty.homMk (coherentSheavesIncl Y) =
      ObjectProperty.homMk (coherentSheavesIncl X) ≫ fqc)
    (hgc : gc ≫ ObjectProperty.homMk (coherentSheavesIncl Y) =
      ObjectProperty.homMk (coherentSheavesIncl Y') ≫ gqc)
    (hpc : pc ≫ ObjectProperty.homMk (coherentSheavesIncl Y') =
      ObjectProperty.homMk (coherentSheavesIncl _) ≫ pqc)
    (hqc : qc ≫ ObjectProperty.homMk (coherentSheavesIncl X) =
      ObjectProperty.homMk (coherentSheavesIncl _) ≫ qqc)
    (hβc : βc ≫ coherentSheavesIncl Y = (coherentSheavesIncl _ ▷ Δ[1]) ≫ β)
    (b₀ : ι₀ ≫ βc = (qc ≫ fc).hom) (b₁ : ι₁ ≫ βc = (pc ≫ gc).hom)
    (hβc' : IsInvertibleTransformation βc) (a c) :
    let e := HoCat.compositeIso (p := qc) (f := fc) (p' := pc) (f' := gc) βc b₀ b₁ hβc'
    (∀ v : (HoCat.functor fc).obj a ⟶ (HoCat.functor gc).obj c,
        ∃ x : Factorisation ⊤ (HoCat.functor qc) (HoCat.functor pc) a c, x.value e = v) ∧
      ∀ x y : Factorisation ⊤ (HoCat.functor qc) (HoCat.functor pc) a c,
        x.value e = y.value e → Relation.EqvGen Factorisation.Step x y := by
  obtain ⟨γ', hγ', hγi'⟩ := isExchangeEquivalence_of_schemes hX hY adjf g adjp
  have hγi : IsInvertibleTransformation γ :=
    (InfinityCat.Adjunction.isInvertibleTransformation_iff_of_isExchangeMap hγ hγ').2 hγi'
  let incl (Z : Prestack k) hZ : (⟨coherentSheaves Z, hZ⟩ : SSet.QCat.{u + 1}) ⟶
    ⟨(QCoh Z : SSet.{u + 1}), quasicategory_qcoh Z⟩ := ObjectProperty.homMk (coherentSheavesIncl Z)
  have hff : ∀ (Z : Prestack k) hZ, (HoCat.functor (incl Z hZ)).Full ∧
      (HoCat.functor (incl Z hZ)).Faithful := fun Z hZ =>
    have := quasicategory_qcoh Z
    have h := (isFullyFaithful_fullSubcomplex_ι (coherentObjects Z)).toQuasicategory
    ⟨full_functor_of_isFullyFaithful (f := incl Z hZ) h,
      faithful_functor_of_isFullyFaithful (f := incl Z hZ) h⟩
  have := (hff Y hCY).2
  have := (hff X hCX).1
  have := (hff X hCX).2
  have := (hff Y' hCY').1
  have := (hff Y' hCY').2
  have := (hff _ hCP).1
  obtain ⟨a, rfl⟩ := HomotopyCategory.mk_surjective a
  obtain ⟨c, rfl⟩ := HomotopyCategory.mk_surjective c
  obtain ⟨M, s, hc, hb⟩ := exists_approximation_of_amplitude (fibreProduct.fst g f)
    (fibreProduct.snd g f) hP hX hY' pqc adjp (exists_amplitude_pushforward _ hP.1.2
      hP.hasAffineDiagonal hY'.hasAffineDiagonal pqc adjp) a c
  have hex := InfinityCat.unique_factorisation_of_exchange (l := atBot) hγ hβ hγi hβi
    (S := fun b => ∃ b₀, (HoCat.functor (incl _ hCP)).obj b₀ = b)
    (a := (HoCat.functor (incl X hCX)).obj (HomotopyCategory.mk a))
    (c := (HoCat.functor (incl Y' hCY')).obj (HomotopyCategory.mk c))
    (M := fun n => (HoCat.functor (incl _ hCP)).obj (HomotopyCategory.mk (M n))) s
    (fun n => ⟨HomotopyCategory.mk (M n), rfl⟩) hc (by
      rintro _ ⟨b₀, rfl⟩
      obtain ⟨b₀, rfl⟩ := HomotopyCategory.mk_surjective b₀
      exact hb b₀)
  exact Factorisation.restrict_unique_value _ _ _ _ _ _
    (HoCat.compositeIso_restrict hqc hfc hpc hgc hβc b₀ b₁ hβc' hβ.2.2.1 hβ.2.2.2.1 hβi)
    (fun b => ⟨b, rfl⟩) (fun b hb => hb.imp fun _ h => ⟨eqToIso h⟩) hex.1 hex.2

end Factorisation

/-- An isomorphism of pushforwards of ind-coherent sheaves lies over that of quasi-coherent sheaves,
through identifications of the four functors. -/
theorem IsPushforwardTransformation.exists_isExtensionOfSquare
    {Fq : (indCoherentSheaves (fibreProduct g f) : SSet.{u + 1}) ⟶
      (indCoherentSheaves X : SSet.{u + 1})}
    {Ff : (indCoherentSheaves X : SSet.{u + 1}) ⟶ (indCoherentSheaves Y : SSet.{u + 1})}
    {Fp : (indCoherentSheaves (fibreProduct g f) : SSet.{u + 1}) ⟶
      (indCoherentSheaves Y' : SSet.{u + 1})}
    {Fg : (indCoherentSheaves Y' : SSet.{u + 1}) ⟶ (indCoherentSheaves Y : SSet.{u + 1})}
    {α : (indCoherentSheaves (fibreProduct g f) : SSet.{u + 1}) ⊗ Δ[1] ⟶
      (indCoherentSheaves Y : SSet.{u + 1})}
    (h : IsPushforwardTransformation g f jX jY jY' jP Fq Ff Fp Fg α)
    (hX : IsSchemeAlmostFiniteType X) (hY : IsSchemeAlmostFiniteType Y)
    (hY' : IsSchemeAlmostFiniteType Y') (hP : IsSchemeAlmostFiniteType (fibreProduct g f)) :
    ∃ ΨX ΨY ΨY' ΨP, (IsIndExtension jX ΨX ∧ IsIndExtension jY ΨY ∧ IsIndExtension jY' ΨY' ∧
        IsIndExtension jP ΨP) ∧ IsInvertibleTransformation α ∧
      (IsContinuousLeftExact ΨP ΨX Fq ∧ IsContinuousLeftExact ΨX ΨY Ff ∧
        IsContinuousLeftExact ΨP ΨY' Fp ∧ IsContinuousLeftExact ΨY' ΨY Fg) ∧
      ∃ (fqc : _) (gqc : _) (pqc : _) (qqc : _) (adjf : InfinityCat.Adjunction (qcohPullback f) fqc)
        (adjg : InfinityCat.Adjunction (qcohPullback g) gqc)
        (adjp : InfinityCat.Adjunction (qcohPullback (fibreProduct.fst g f)) pqc)
        (adjq : InfinityCat.Adjunction (qcohPullback (fibreProduct.snd g f)) qqc)
        (γ : _) (β : _) (θq : _) (θf : _) (θp : _) (θg : _),
        IsExchangeMap adjf adjp (qcohPullback g) (qcohPullback (fibreProduct.snd g f))
            (fibreProduct.pullbackTransformation g f) γ ∧
          IsExchangeMap adjq adjg fqc pqc γ β ∧
          IsExtensionOfSquare ΨP ΨX ΨY' ΨY Fq Ff Fp Fg qqc.hom fqc.hom pqc.hom gqc.hom θq θf θp θg
            α β := by
  obtain ⟨⟨hFq, hFf, hFp, hFg⟩, hα, ⟨pick, eX, eY, eY', eP, hq, hf, hp, hg, _, _, _, _, γ, β, h⟩,
    -⟩ := h
  exact ⟨_, _, _, _, ⟨(pick eX).2, (pick eY).2, (pick eY').2, (pick eP).2⟩, hα,
    ⟨(hFq.isContinuousLeftExact hP hX (pick eP).2 (pick eX).2 (pick hq).2).1,
      (hFf.isContinuousLeftExact hX hY (pick eX).2 (pick eY).2 (pick hf).2).1,
      (hFp.isContinuousLeftExact hP hY' (pick eP).2 (pick eY').2 (pick hp).2).1,
      (hFg.isContinuousLeftExact hY' hY (pick eY').2 (pick eY).2 (pick hg).2).1⟩,
    _, _, _, _, (pick hf).2, (pick hg).2, (pick hp).2, (pick hq).2, γ, β, _, _, _, _, h⟩

/-- **Base change for ind-coherent sheaves** along proper maps: the exchange map of the isomorphism
between the composite pushforwards is invertible. -/
theorem IsPushforwardTransformation.isExchangeEquivalence
    {Fq : (⟨_, hIP⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hIX⟩}
    {Ff : (⟨_, hIX⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hIY⟩}
    {Fp : (⟨_, hIP⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hIY'⟩}
    {Fg : (⟨_, hIY'⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hIY⟩}
    {Gp : (⟨_, hIY'⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hIP⟩}
    {Gf : (⟨_, hIY⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hIX⟩}
    {α : (indCoherentSheaves (fibreProduct g f) : SSet.{u + 1}) ⊗ Δ[1] ⟶
      (indCoherentSheaves Y : SSet.{u + 1})}
    (h : IsPushforwardTransformation g f jX jY jY' jP Fq.hom Ff.hom Fp.hom Fg.hom α)
    (Ap : InfinityCat.Adjunction Fp Gp) (Af : InfinityCat.Adjunction Ff Gf)
    (hX : IsSchemeAlmostFiniteType X) (hY : IsSchemeAlmostFiniteType Y)
    (hY' : IsSchemeAlmostFiniteType Y') (hf : IsProperMap f.hom) (hg : IsProperMap g.hom) :
    IsExchangeEquivalence Ap Af Fq Fg α := by
  obtain ⟨hP, hp, hq⟩ := isSchemeAlmostFiniteType_fibreProduct hX hY hY' hf hg
  obtain ⟨ΨX, ΨY, ΨY', ΨP, ⟨hΨX, hΨY, hΨY', hΨP⟩, hα, ⟨cq, cf, cp, cg⟩, fqc, gqc, pqc, qqc, adjf,
    adjg, adjp, adjq, γ, β, θq, θf, θp, θg, hγ, hβ, hext⟩ :=
      h.exists_isExtensionOfSquare hX hY hY' hP
  have := quasicategory_dgAlgebra k
  have hti : IsInvertibleTransformation (fibreProduct.pullbackTransformation g f) :=
    isInvertibleTransformation_pullbackHomotopy (isCoCartesianFamily_moduleFamilyProj k) _ _
  have hβi : IsInvertibleTransformation β :=
    InfinityCat.Adjunction.isInvertibleTransformation_iteratedExchange hγ hβ hti
  -- the restrictions to coherent sheaves
  obtain ⟨fc, hfc⟩ := exists_coherentRestriction
    (forall_mem_coherentObjects_pushforward _ _ f hX hY hf _ _ fqc ⟨adjf⟩)
  obtain ⟨gc, hgc⟩ := exists_coherentRestriction
    (forall_mem_coherentObjects_pushforward _ _ g hY' hY hg _ _ gqc ⟨adjg⟩)
  obtain ⟨pc, hpc⟩ := exists_coherentRestriction
    (forall_mem_coherentObjects_pushforward _ _ _ hP hY' hp _ _ pqc ⟨adjp⟩)
  obtain ⟨qc, hqc⟩ := exists_coherentRestriction
    (forall_mem_coherentObjects_pushforward _ _ _ hP hX hq _ _ qqc ⟨adjq⟩)
  obtain ⟨βc, hβc, βc₀, βc₁⟩ := exists_lift_homotopy_fullSubcomplex
    (P := coherentObjects Y) (t := (coherentSheavesIncl _ ▷ Δ[1]) ≫ β) (a₀ := qc ≫ fc)
    (a₁ := pc ≫ gc)
    (by rw [ι₀_comp_assoc, hβ.2.2.1, Category.assoc, hfc, ← Category.assoc qc, hqc,
          Category.assoc])
    (by rw [ι₁_comp_assoc, hβ.2.2.2.1, Category.assoc, hgc, ← Category.assoc pc, hpc,
          Category.assoc])
  have hβci : IsInvertibleTransformation βc := fun x => isInvertibleEdge_fullSubcomplex _
    ((hβc ▸ hβi.restrict (coherentSheavesIncl _) :
      IsInvertibleTransformation (βc ≫ coherentSheavesIncl Y)) x)
  -- the right adjoints preserve filtered colimits
  have hGf : InfinityCat.PreservesFilteredColimits.{u} Gf.hom := fun K hK p c _ hc =>
    (exists_cocontinuous_rightAdjoint hX hY hΨX.1 hΨY.1 adjf hfc (cf.isFilteredExtension hX hY hΨX
      hΨY ⟨θf, hext.2.1⟩ hfc)).2 Gf Af K hK p c hc
  have hGp : InfinityCat.PreservesFilteredColimits.{u} Gp.hom := fun K hK p c _ hc =>
    (exists_cocontinuous_rightAdjoint hP hY' hΨP.1 hΨY'.1 adjp hpc (cp.isFilteredExtension hP hY'
      hΨP hΨY' ⟨θp, hext.2.2.1⟩ hpc)).2 Gp Ap K hK p c hc
  -- the squares on coherent, ind-coherent and quasi-coherent sheaves
  let CX : SSet.QCat.{u + 1} := ⟨coherentSheaves X, hΨX.1.fst⟩
  let CY : SSet.QCat.{u + 1} := ⟨coherentSheaves Y, hΨY.1.fst⟩
  let CY' : SSet.QCat.{u + 1} := ⟨coherentSheaves Y', hΨY'.1.fst⟩
  let CP : SSet.QCat.{u + 1} := ⟨coherentSheaves (fibreProduct g f), hΨP.1.fst⟩
  let incl (Z : Prestack k) hZ : (⟨coherentSheaves Z, hZ⟩ : SSet.QCat.{u + 1}) ⟶
    ⟨(QCoh Z : SSet.{u + 1}), quasicategory_qcoh Z⟩ := ObjectProperty.homMk (coherentSheavesIncl Z)
  let mX : (⟨_, hIX⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, quasicategory_qcoh X⟩ := ObjectProperty.homMk ΨX
  let mY : (⟨_, hIY⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, quasicategory_qcoh Y⟩ := ObjectProperty.homMk ΨY
  let mY' : (⟨_, hIY'⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, quasicategory_qcoh Y'⟩ := ObjectProperty.homMk ΨY'
  let mP : (⟨_, hIP⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, quasicategory_qcoh _⟩ := ObjectProperty.homMk ΨP
  have hΨ := IsExtensionOfSquare.map_compositeIso_comp (jB := mP) (jA := mX) (jC := mY') (jD := mY)
    (P := Fq) (F := Ff) (F' := Fp) (G := Fg) (IP := qqc) (IF := fqc) (IF' := pqc) (IG := gqc) hext
    hα hβi
  let fc' : CX ⟶ CY := ObjectProperty.homMk fc
  let gc' : CY' ⟶ CY := ObjectProperty.homMk gc
  let pc' : CP ⟶ CY' := ObjectProperty.homMk pc
  let qc' : CP ⟶ CX := ObjectProperty.homMk qc
  have hfc' : fc' ≫ incl Y hΨY.1.fst = incl X hΨX.1.fst ≫ fqc := ObjectProperty.hom_ext _ hfc
  have hgc' : gc' ≫ incl Y hΨY.1.fst = incl Y' hΨY'.1.fst ≫ gqc := ObjectProperty.hom_ext _ hgc
  have hpc' : pc' ≫ incl Y' hΨY'.1.fst = incl _ hΨP.1.fst ≫ pqc := ObjectProperty.hom_ext _ hpc
  have hqc' : qc' ≫ incl X hΨX.1.fst = incl _ hΨP.1.fst ≫ qqc := ObjectProperty.hom_ext _ hqc
  have hr := HoCat.compositeIso_restrict hqc' hfc' hpc' hgc' hβc βc₀ βc₁ hβci hβ.2.2.1 hβ.2.2.2.1
    hβi
  obtain ⟨ψX⟩ := hΨX.nonempty_iso
  obtain ⟨ψY⟩ := hΨY.nonempty_iso
  obtain ⟨ψY'⟩ := hΨY'.nonempty_iso
  obtain ⟨ψP⟩ := hΨP.nonempty_iso
  obtain ⟨eq, heq⟩ := exists_iso_coherentRestriction hP hX hΨP hΨX cq ψP ψX
    (HoCat.compositeIso (p := mP) (f := qqc) (p' := Fq) (f' := mX) θq hext.1.1 hext.1.2.1
      hext.1.2.2) (eqToIso (HoCat.functor_square hqc'))
  obtain ⟨ef, hef⟩ := exists_iso_coherentRestriction hX hY hΨX hΨY cf ψX ψY
    (HoCat.compositeIso (p := mX) (f := fqc) (p' := Ff) (f' := mY) θf hext.2.1.1 hext.2.1.2.1
      hext.2.1.2.2) (eqToIso (HoCat.functor_square hfc'))
  obtain ⟨ep, hep⟩ := exists_iso_coherentRestriction hP hY' hΨP hΨY' cp ψP ψY'
    (HoCat.compositeIso (p := mP) (f := pqc) (p' := Fp) (f' := mY') θp hext.2.2.1.1 hext.2.2.1.2.1
      hext.2.2.1.2.2) (eqToIso (HoCat.functor_square hpc'))
  obtain ⟨eg, heg⟩ := exists_iso_coherentRestriction hY' hY hΨY' hΨY cg ψY' ψY
    (HoCat.compositeIso (p := mY') (f := gqc) (p' := Fg) (f' := mY) θg hext.2.2.2.1.1
      hext.2.2.2.1.2.1 hext.2.2.2.1.2.2) (eqToIso (HoCat.functor_square hgc'))
  have he := lift_comp_eq (K := fun y => y.as.as ∈ boundedBelow ΨY)
    (hK := fun x _ hy => hΨY.bijective_map hY hy x.as.as)
    (hD := fun d => hΨY.app_mem_boundedBelow hY d.as.as) (hP := heq) (hF := hef) (hF' := hep)
    (hG := heg) (hΨ := hΨ) (hr := hr)
  obtain ⟨hst, hco, -⟩ := isStableCategory_indCoherentSheaves hX
  obtain ⟨z, -⟩ := (isStableCategory_coherentSheaves hX).1.exists_zero
  let jX' : CX ⟶ ⟨_, hIX⟩ := ObjectProperty.homMk jX
  let jY₀ : CY ⟶ ⟨_, hIY⟩ := ObjectProperty.homMk jY
  let jY₁ : CY' ⟶ ⟨_, hIY'⟩ := ObjectProperty.homMk jY'
  let jP' : CP ⟶ ⟨_, hIP⟩ := ObjectProperty.homMk jP
  exact IsIndCompletion.isExchangeEquivalence_of_factorisations (P := qc') (F := fc') (F' := pc')
    (G := gc') (jA := jX') (jB := jP') (jC := jY₁) (jD := jY₀) hext.2.2.2.2.1.1 hext.2.2.2.2.1.2 hα
    Af Ap hΨX.1 hΨP.1 hΨY'.1 hΨY.1 hst hco z cq.preservesFilteredColimits
    cg.preservesFilteredColimits hGf hGp eq ef ep eg _ he
    (unique_factorisation_pushforward hX hY hY' hP hγ hβ hβi hfc' hgc' hpc' hqc' hβc βc₀ βc₁ hβci)

end DerivedGeometry.Prestack

end
