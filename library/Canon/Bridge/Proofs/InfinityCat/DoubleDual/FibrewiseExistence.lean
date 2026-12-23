import Canon.Bridge.Proofs.InfinityCat.DoubleDual.Transport
import Canon.Bridge.Proofs.InfinityCat.FibrewiseInd.DoubleDualFamily
import Canon.Bridge.Proofs.InfinityCat.IndExtension.Extension
import Canon.InfinityCat.FibrewiseIndCompletion
import Canon.Lemmas.InfinityCat.AssociatedEdge
import Canon.Lemmas.InfinityCat.FullSubfamily
import Canon.Lemmas.InfinityCat.IndCompletionIso
import Canon.Lemmas.InfinityCat.Transport.Equivalence
import Canon.Lemmas.InfinityCat.TransportCalculus

/-!
# Existence of fibrewise Ind-completions

A coCartesian fibration with essentially small fibres has a fibrewise Ind-completion.  Evaluation
maps it to the family of double duals of its fibres, whose transport functors are restrictions and
so preserve small filtered colimits; the closures of the values of evaluation under these colimits
are stable under transport, and the full subfamily on them is the fibrewise Ind-completion.

See more: Lurie, *Higher topos theory*, Propositions 5.3.5.10 and 5.3.5.11.

## Main results

* `InfinityCat.exists_isFibrewiseIndCompletion`, and
  `InfinityCat.IsSpacesLike.exists_isFibrewiseIndCompletion` for any model of the spaces.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open CobordismGeneral.Localisation
open scoped Cardinal
open MonoidalClosed (pre)

universe w v u

noncomputable section

namespace InfinityCat

variable {X Y Z S : SSet.{u}}

/-- On a full subfamily whose fibres are closures under filtered colimits the associated functors
preserve filtered colimits with those of the family. -/
theorem preservesFilteredColimits_fullSubfamily {q : Z ⟶ S} (hq : IsCoCartesianFibration q)
    {P : Set (Z _⦋0⦌)} (hP : IsPushforwardClosed q P) {s t : S _⦋0⦌}
    (hcol : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (d : K ⟶ (fibre q s : SSet.{u})),
      SSet.IsCardinalFiltered.{w} ℵ₀ K → ∃ c : (coconeSpace d) _⦋0⦌, SSet.IsColimitCocone c)
    {A : Set ((fibre q s : SSet.{u}) _⦋0⦌)} (hA : ∀ x, x.1 ∈ P ↔ x ∈ filteredClosure.{w} A)
    {f : Edge s t} {F₀ : (fibre q s : SSet.{u}) ⟶ fibre q t} (hF₀ : IsAssociatedFunctor q f F₀)
    (hpres : PreservesFilteredColimits.{w} F₀)
    {F : (fibre ((fullSubcomplex Z P).ι ≫ q) s : SSet.{u}) ⟶
      fibre ((fullSubcomplex Z P).ι ≫ q) t}
    (hF : IsAssociatedFunctor ((fullSubcomplex Z P).ι ≫ q) f F) :
    PreservesFilteredColimits.{w} F := by
  have := hq.1
  have hr := isCoCartesianFibration_fullSubfamily hq hP
  have := hr.1
  obtain ⟨k, ⟨hkq, hkc⟩, hk₀, hk₁⟩ := id hF₀
  obtain ⟨θs, hθs⟩ : ∃ θ : (fibre ((fullSubcomplex Z P).ι ≫ q) s : SSet.{u}) ≅
      (fullSubcomplex (fibre q s : SSet.{u}) (filteredClosure.{w} A) : SSet.{u}),
      θ.hom ≫ (fullSubcomplex _ _).ι ≫ (fibre q s).ι =
        (fibre _ s).ι ≫ (fullSubcomplex Z P).ι := by
    rw [← show {x | x.1 ∈ P} = filteredClosure.{w} A from Set.ext hA]
    obtain ⟨θ, _, hθ⟩ := exists_isIso_fibre_fullSubfamily q P s
    exact ⟨asIso θ, hθ⟩
  obtain ⟨θt, _, hθt⟩ := exists_isIso_fibre_fullSubfamily q P t
  have hmem : ∀ x : (fibre q s : SSet.{u}) _⦋0⦌, x.1 ∈ P → (F₀.app _ x).1 ∈ P := by
    intro x hx
    have h₀ : Z.δ 1 (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ k)) = x.1 :=
      (δ_one_component k x).trans (ConcreteCategory.congr_hom (NatTrans.congr_app hk₀ _) x)
    have h₁ : Z.δ 0 (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ k)) = (F₀.app _ x).1 :=
      (δ_zero_component k x).trans (ConcreteCategory.congr_hom (NatTrans.congr_app hk₁ _) x)
    exact h₁ ▸ hP _ (hkc x) (h₀ ▸ hx)
  let R : (fullSubcomplex (fibre q s : SSet.{u}) (filteredClosure.{w} A) : SSet.{u}) ⟶
      (fullSubcomplex (fibre q t : SSet.{u}) {x | x.1 ∈ P} : SSet.{u}) :=
    Subcomplex.lift ((fullSubcomplex _ _).ι ≫ F₀) (range_le_fullSubcomplex _ fun x ↦
      hmem _ ((hA _).2 ((vertex_mem_fullSubcomplex_iff _).1 x.2)))
  let F₁ := θs.hom ≫ R ≫ inv θt
  have hF₁ι : F₁ ≫ (fibre _ t).ι ≫ (fullSubcomplex Z P).ι =
      (θs.hom ≫ (fullSubcomplex _ _).ι) ≫ F₀ ≫ (fibre q t).ι := by
    simp only [F₁, R, Category.assoc, ← hθt, IsIso.inv_hom_id_assoc, Subcomplex.lift_ι_assoc]
  let k₀ := (θs.hom ≫ (fullSubcomplex _ _).ι) ▷ Δ[1] ≫ k
  have hend₀ : ι₀ ≫ k₀ = (fibre _ s).ι ≫ (fullSubcomplex Z P).ι := by
    rw [ι₀_comp_assoc, hk₀, Category.assoc, hθs]
  have hend₁ : ι₁ ≫ k₀ = F₁ ≫ (fibre _ t).ι ≫ (fullSubcomplex Z P).ι := by
    rw [ι₁_comp_assoc, hk₁, hF₁ι]
  have hk₀P : ∀ v, k₀.app _ v ∈ P := by
    rintro ⟨x, c⟩
    obtain ⟨n, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective c
    fin_cases n
    · refine Set.mem_of_eq_of_mem (Eq.trans ?_
        (ConcreteCategory.congr_hom (NatTrans.congr_app hend₀ _) x))
        ((vertex_mem_fullSubcomplex_iff _).1 x.1.2)
      exact congrArg (k₀.app _) (Prod.ext rfl (const_app_zero _ x).symm)
    · refine Set.mem_of_eq_of_mem (Eq.trans ?_
        (ConcreteCategory.congr_hom (NatTrans.congr_app hend₁ _) x))
        ((vertex_mem_fullSubcomplex_iff _).1 (F₁.app _ x).1.2)
      exact congrArg (k₀.app _) (Prod.ext rfl (const_app_zero _ x).symm)
  have hF₁ : IsAssociatedFunctor ((fullSubcomplex Z P).ι ≫ q) f F₁ := by
    refine ⟨Subcomplex.lift k₀ (range_le_fullSubcomplex k₀ hk₀P), ⟨?_, fun v ↦ ?_⟩, ?_, ?_⟩
    · rw [Subcomplex.lift_ι_assoc, Category.assoc, hkq, whiskerRight_snd_assoc]
    · refine isCoCartesianEdge_fullSubcomplex_ι_comp q P _ ?_
      rw [← SSet.yonedaEquiv_comp, Category.assoc, Subcomplex.lift_ι, lift_whiskerRight_assoc,
        const_comp]
      exact hkc _
    · rw [← cancel_mono (fullSubcomplex Z P).ι, Category.assoc, Subcomplex.lift_ι, hend₀]
    · exact (cancel_mono (fullSubcomplex Z P).ι).1 ((Category.assoc _ _ _).trans
        ((congrArg (ι₁ ≫ ·) (Subcomplex.lift_ι _ _)).trans (hend₁.trans
          (Category.assoc _ _ _).symm)))
  have hR := preservesFilteredColimits_restrict_filteredClosure hcol hpres R
    (Subcomplex.lift_ι _ _)
  exact (hR.iso_comp_iso θs (asIso θt).symm).of_areNaturallyEquivalent
    (IsAssociatedFunctor.areNaturallyEquivalent hr rfl hF₁ hF)

/-- A map of families whose fibres are fully faithful with compact values, into a family whose
fibres have filtered colimits and whose associated functors preserve them, gives a fibrewise
Ind-completion on the closures of its values. -/
theorem exists_isFibrewiseIndCompletion_of_fibres {p : X ⟶ S} {q : Z ⟶ S} {i : X ⟶ Z}
    (hp : IsCoCartesianFibration p) (hq : IsCoCartesianFibration q) (h : i ≫ q = p)
    (hi : ∀ e, IsCoCartesianEdge p e → IsCoCartesianEdge q (i.app _ e))
    (hcol : ∀ s : S _⦋0⦌, HasSmallColimits.{w} (fibre q s : SSet.{u}))
    (hgen : ∀ s, IsFullyFaithful (fibreMap i h s) ∧
      ∀ x, SSet.IsCardinalCompact.{w} ℵ₀ ((fibreMap i h s).app _ x))
    (hpush : ∀ s t (f : Edge s t) (F : (fibre q s : SSet.{u}) ⟶ fibre q t),
      IsAssociatedFunctor q f F → PreservesFilteredColimits.{w} F) :
    ∃ (Z : SSet.{u}) (q : Z ⟶ S) (i : X ⟶ Z), IsFibrewiseIndCompletion.{w} p q i := by
  have := hp.1
  have := hq.1
  let T : ∀ s : S _⦋0⦌, Set ((fibre q s : SSet.{u}) _⦋0⦌) := fun s ↦
    filteredClosure.{w} (Set.range ((fibreMap i h s).app (op ⦋0⦌)))
  have hT : ∀ s t (f : Edge s t) (F : (fibre q s : SSet.{u}) ⟶ fibre q t),
      IsAssociatedFunctor q f F → ∀ x ∈ T s, F.app _ x ∈ T t := by
    intro s t f F hF x hx
    refine app_mem_filteredClosure (hpush s t f F hF) ?_ hx
    rintro _ ⟨a, rfl⟩
    obtain ⟨e, he₁, he, hce⟩ := hp.2 a.1 f.edge
      (f.src_eq.trans ((vertex_mem_fibre_iff _ _ _).1 a.2).symm)
    let y : (fibre p t : SSet.{u}) _⦋0⦌ := ⟨X.δ 0 e, (vertex_mem_fibre_iff _ _ _).2
      (by rw [δ_naturality_apply, he, f.tgt_eq])⟩
    refine mem_filteredClosure_of_vertexIso
      ((vertexIso_app_of_isCoCartesianEdge hq hF (hi e hce) ?_ ?_ ?_).map Iso.symm)
      (subset_filteredClosure ⟨y, rfl⟩)
    · exact (δ_naturality_apply i 1 e).symm.trans (congrArg (i.app _) he₁)
    · exact (δ_naturality_apply i 0 e).symm
    · rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, h, he]
  let P : Set (Z _⦋0⦌) := {z | ⟨z, (vertex_mem_fibre_iff _ _ _).2 rfl⟩ ∈ T (q.app _ z)}
  have hPT : ∀ s (x : (fibre q s : SSet.{u}) _⦋0⦌), x.1 ∈ P ↔ x ∈ T s := by
    rintro s ⟨z, hz⟩
    obtain rfl := (vertex_mem_fibre_iff _ _ _).1 hz
    exact Iff.rfl
  have hP : IsPushforwardClosed q P := by
    intro e he hx
    let f : Edge (q.app _ (Z.δ 1 e)) (q.app _ (Z.δ 0 e)) :=
      Edge.mk (q.app _ e) (δ_naturality_apply q 1 e).symm (δ_naturality_apply q 0 e).symm
    obtain ⟨F, hF⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hq f
    exact mem_filteredClosure_of_vertexIso
      (vertexIso_app_of_isCoCartesianEdge hq hF he rfl rfl rfl) (hT _ _ f F hF _ hx)
  have hiP : ∀ x, i.app _ x ∈ P := fun x ↦
    let a : (fibre p (p.app _ x) : SSet.{u}) _⦋0⦌ := ⟨x, (vertex_mem_fibre_iff _ _ _).2 rfl⟩
    (hPT _ ((fibreMap i h _).app _ a)).2 (subset_filteredClosure ⟨a, rfl⟩)
  let j : X ⟶ (fullSubcomplex Z P : SSet.{u}) :=
    Subcomplex.lift i (range_le_fullSubcomplex i hiP)
  let r : (fullSubcomplex Z P : SSet.{u}) ⟶ S := (fullSubcomplex Z P).ι ≫ q
  have hj : j ≫ r = p := by rw [Subcomplex.lift_ι_assoc, h]
  have hr : IsCoCartesianFibration r := isCoCartesianFibration_fullSubfamily hq hP
  have := hr.1
  have hθ : ∀ s, ∃ θ : (fibre r s : SSet.{u}) ≅
      (fullSubcomplex (fibre q s : SSet.{u}) (T s) : SSet.{u}),
      θ.hom ≫ (fullSubcomplex _ _).ι ≫ (fibre q s).ι = (fibre r s).ι ≫ (fullSubcomplex Z P).ι := by
    intro s
    rw [show T s = {x | x.1 ∈ P} from (Set.ext fun x ↦ (hPT s x)).symm]
    obtain ⟨θ, _, hθ⟩ := exists_isIso_fibre_fullSubfamily q P s
    exact ⟨asIso θ, hθ⟩
  refine ⟨_, r, j, hp, hr, fun e he ↦ isCoCartesianEdge_fullSubcomplex_ι_comp q P _ (hi e he),
    ⟨hj, fun s ↦ ?_⟩, fun s t f F hF ↦ ?_⟩
  · obtain ⟨θ, hθι⟩ := hθ s
    have hg : (fibreMap j hj s ≫ θ.hom) ≫ (fullSubcomplex _ _).ι = fibreMap i h s := by
      rw [← cancel_mono (fibre q s).ι, Category.assoc, Category.assoc, hθι, fibreMap,
        Subcomplex.lift_ι_assoc, Category.assoc, Subcomplex.lift_ι, fibreMap, Subcomplex.lift_ι]
    exact (isIndCompletion_lift_filteredClosure (fun K hK p _ ↦ hcol s K hK p) (hgen s).1
      (hgen s).2 _ hg).of_iso (Iso.refl _) θ.symm (by simp)
  · obtain ⟨F₀, hF₀⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hq f
    exact preservesFilteredColimits_fullSubfamily hq hP (fun K hK p _ ↦ hcol s K hK p) (hPT s)
      hF₀ (hpush s t f F₀ hF₀) hF

/-- The double duals in a quasicategory like the spaces give a fibrewise Ind-completion of every
family with essentially small members. -/
theorem IsSpacesLike.exists_isFibrewiseIndCompletion {E : SSet.{u}} {pt : E _⦋0⦌}
    (hE : IsSpacesLike.{w} E pt) {p : X ⟶ S} (hp : IsCoCartesianFibration p)
    (hsmall : ∀ s : S _⦋0⦌, ∃ (C : SSet.{u}) (_ : ∀ n, Small.{w} (C.obj n))
      (φ : C ⟶ (fibre p s : SSet.{u})), IsEquivalence φ) :
    ∃ (Z : SSet.{u}) (q : Z ⟶ S) (i : X ⟶ Z), IsFibrewiseIndCompletion.{w} p q i := by
  have := hE.quasicategory
  let V : CatObj.{u} := (⟨E, inferInstance⟩ : SSet.QCat.{u})
  obtain ⟨Z, q, i, h, A, b, hq, hi, hfib, htr⟩ := exists_doubleDual_family V hp
  have := hp.1
  have := hq.1
  have hcol : ∀ s, HasSmallColimits.{w} (fibre q s : SSet.{u}) := fun s ↦
    (hfib s).1.hasSmallColimits_iff.1 (hasSmallColimits_of_hasColimitsOfShape fun K hK ↦
      hasColimitsOfShape_functors (hE.hasColimits K hK))
  have hgen : ∀ s, IsFullyFaithful (fibreMap i h s) ∧
      ∀ x, SSet.IsCardinalCompact.{w} ℵ₀ ((fibreMap i h s).app _ x) := by
    intro s
    obtain ⟨hb, a, ha, hn⟩ := hfib s
    obtain ⟨C, hC, φ, hφ⟩ := hsmall s
    have := ha.2.1
    have hψ := hφ.comp ha
    have heq := (areNaturallyEquivalent_of_natEquiv hn).symm
    refine ⟨(isFullyFaithful_iff_isHomEquivalence.2 (SSet.IsHomEquivalence.comp
        (isFullyFaithful_iff_isHomEquivalence.1 ha.isFullyFaithful) (SSet.IsHomEquivalence.comp
          (isFullyFaithful_iff_isHomEquivalence.1
            (isFullyFaithful_toDoubleDual_of_equivalence hE hψ))
          (isFullyFaithful_iff_isHomEquivalence.1 hb.isFullyFaithful)))).of_areNaturallyEquivalent
      heq, fun x ↦ ?_⟩
    exact isCardinalCompact_of_vertexIso (vertexIso_app_of_areNaturallyEquivalent heq.symm x)
      (hb.isCardinalCompact_app
        (isCardinalCompact_toDoubleDual_of_equivalence hE hψ (a.app _ x)))
  have hpush : ∀ s t (f : Edge s t) (F : (fibre q s : SSet.{u}) ⟶ fibre q t),
      IsAssociatedFunctor q f F → PreservesFilteredColimits.{w} F := by
    intro s t f F hF
    obtain ⟨g, hn⟩ := htr s t f F hF
    obtain ⟨hbs, hbt, G, h₁, h₂⟩ := id (hfib s).1
    have hG : IsEquivalence G := ⟨hbt, hbs, b s, h₂.symm, h₁.symm⟩
    have e₁ := (areNaturallyEquivalent_of_natEquiv hn).comp_left G
    have e₂ := h₂.comp_right F
    rw [Category.assoc, Category.id_comp] at e₂
    have e : AreNaturallyEquivalent
        (G ≫ (pre ((pre g).app E)).app E ≫ b t) F :=
      e₁.symm.trans e₂
    have := hbs
    have := hbt
    have := (hfib t).1.1
    have := (hfib t).1.2.1
    exact (hG.preservesFilteredColimits.comp_preserves
      ((preservesFilteredColimits_pre _ fun K hK ↦ hE.hasColimits K hK).comp_preserves
        (hfib t).1.preservesFilteredColimits)).of_areNaturallyEquivalent e
  exact exists_isFibrewiseIndCompletion_of_fibres hp hq h hi hcol hgen hpush

/-- **Existence of fibrewise Ind-completions** for families with essentially small members. -/
theorem exists_isFibrewiseIndCompletion {X S : SSet.{max v (w + 1)}} {p : X ⟶ S}
    (hp : IsCoCartesianFibration p)
    (hsmall : ∀ s : S _⦋0⦌, ∃ (C : SSet.{max v (w + 1)}) (_ : ∀ n, Small.{w} (C.obj n))
      (φ : C ⟶ (fibre p s : SSet.{max v (w + 1)})), IsEquivalence φ) :
    ∃ (Z : SSet.{max v (w + 1)}) (q : Z ⟶ S) (i : X ⟶ Z), IsFibrewiseIndCompletion.{w} p q i :=
  isSpacesLike_ulift_kanComplexNerve.{w, v}.exists_isFibrewiseIndCompletion hp hsmall

end InfinityCat
