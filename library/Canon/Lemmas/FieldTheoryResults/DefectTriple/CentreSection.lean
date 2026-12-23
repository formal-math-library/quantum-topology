/-
Centres as a functor on the core, from centres of the single algebras.
-/
import Canon.ChainFactorization.HigherCentre
import Canon.Lemmas.FieldTheoryResults.DefectTriple.SectionRestrictionLifts
import Canon.Lemmas.ChainFactorization.ModuleInclusion
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.BimoduleCategory
import Canon.Lemmas.InfinityCat.CoCartesianEdgesEquivalentOver
import Canon.Lemmas.InfinityCat.CoherentQuasiHorn
import Canon.Lemmas.InfinityCat.FinalOverFibre
import Canon.Lemmas.InfinityCat.Limits.StronglyFinalOp
import Canon.Lemmas.InfinityCat.NerveFibration
import Canon.Lemmas.ChainFactorization.EnvelopeHochschild

/-!
# Centres as a functor on the core

Over a Kan complex of restricted sections, a choice in every fibre of a final object is a coherent
section (Lurie, *Higher topos theory*, Proposition 2.4.4.9).  So when every algebra has a centre,
centres form a functor on the ∞-groupoid of algebras.

## Main results

* `FieldTheoryResults.DefectTriple.exists_section_fibrewise_final`: the coherent section.
* `FieldTheoryResults.DefectTriple.exists_centre_section`: the family of centres.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite InfinityCat Limits

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {P Q V S K : SSet.{u}} {q : V ⟶ S} {v : Q ⟶ S} {u₀ : P ⟶ S}
  {A : Set (((ihom Q).obj V) _⦋0⦌)} {B : Set (((ihom P).obj V) _⦋0⦌)}

/-- The sections over a Kan complex of restricted sections form a coCartesian fibration over it. -/
theorem isCoCartesianFibration_restrict (i : P ⟶ Q) [Mono i] [InnerFibration q] [Quasicategory S]
    [KanComplex K] (h : i ≫ v = u₀)
    (hAB : ∀ s ∈ A, (sections q v).obj (op ⦋0⦌) s → ((pre i).app V).app _ s ∈ B)
    (hA : ∀ x y : ((ihom Q).obj V) _⦋0⦌, AreNaturallyEquivalentOver q
      ((homVertexEquiv Q V).symm x) ((homVertexEquiv Q V).symm y) → x ∈ A → y ∈ A)
    (k : K ⟶ (fullSections q u₀ B : SSet.{u})) :
    IsCoCartesianFibration (pullback.snd (SectionKan.restrict (q := q) i h hAB) k) := by
  let r := SectionKan.restrict (q := q) i h hAB
  have := SectionKan.quasicategory_fullSections q u₀ B
  have hr : InnerFibration r := innerFibration_restrict i h hAB
  have := quasicategory_of_innerFibration r
  have sq : IsPullback (pullback.fst r k) (pullback.snd r k) r k := IsPullback.of_hasPullback r k
  refine ⟨⟨MorphismProperty.of_isPullback sq hr.mem⟩, fun x f hxf => ?_⟩
  have hsrc : (fullSections q u₀ B : SSet.{u}).δ 1 (k.app _ f) =
      r.app _ ((pullback.fst r k).app _ x) := by
    rw [← δ_naturality_apply, hxf]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w _) x).symm
  obtain ⟨x', e, he, hef⟩ := exists_invertible_lift i h hAB hA ((pullback.fst r k).app _ x)
    (Edge.mk (k.app _ f) hsrc rfl) (by
      obtain ⟨I⟩ := SSet.nonempty_invStruct_of_kanComplex (Edge.mk' f)
      exact CoreKan.isInvertibleEdge_of_invStruct ((I.map k).ofEq rfl))
  obtain ⟨e', he't, he'p⟩ := exists_app_of_isPullback sq e.edge f hef
  refine ⟨e', app_ext_of_isPullback sq ?_ ?_, he'p, IsCoCartesianEdge.of_isPullback sq ?_⟩
  · rw [δ_naturality_apply, he't, e.src_eq]
  · rw [δ_naturality_apply, he'p, hxf]
  · rw [he't]
    obtain ⟨I⟩ := he.nonempty_invStruct
    exact isCoCartesianEdge_of_isInvertibleEdge hr e ⟨I.ofEq rfl⟩

/-- Final objects chosen in the fibres over a Kan complex of restricted sections form a coherent
section. -/
theorem exists_section_fibrewise_final (i : P ⟶ Q) [Mono i] [InnerFibration q] [Quasicategory S]
    [KanComplex K] (h : i ≫ v = u₀)
    (hAB : ∀ s ∈ A, (sections q v).obj (op ⦋0⦌) s → ((pre i).app V).app _ s ∈ B)
    (hA : ∀ x y : ((ihom Q).obj V) _⦋0⦌, AreNaturallyEquivalentOver q
      ((homVertexEquiv Q V).symm x) ((homVertexEquiv Q V).symm y) → x ∈ A → y ∈ A)
    (k : K ⟶ (fullSections q u₀ B : SSet.{u}))
    (z : ∀ b : K _⦋0⦌,
      (fibre (SectionKan.restrict (q := q) i h hAB) (k.app _ b) : SSet.{u}) _⦋0⦌)
    (hz : ∀ b, IsStronglyFinal (z b)) :
    ∃ s : K ⟶ (fullSections q v A : SSet.{u}), s ≫ SectionKan.restrict (q := q) i h hAB = k ∧
      ∀ b, s.app _ b = (z b).1 := by
  let r := SectionKan.restrict (q := q) i h hAB
  have := SectionKan.quasicategory_fullSections q u₀ B
  let π := pullback.snd r k
  have sq : IsPullback (pullback.fst r k) π r k := IsPullback.of_hasPullback r k
  have hπ : IsCoCartesianFibration π := isCoCartesianFibration_restrict i h hAB hA k
  let w : ∀ b, (fibre π b : SSet.{u}) _⦋0⦌ := fun b => (fibreIsoOfIsPullback sq b).inv.app _ (z b)
  have hw : ∀ b, IsStronglyFinal (w b) := fun b n σ hσ => by
    let e := fibreIsoOfIsPullback sq b
    obtain ⟨τ, hτ⟩ := hz b n (σ ≫ e.hom) (by
      change e.hom.app _ (σ.app _ _) = z b
      rw [hσ]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id _) (z b))
    exact ⟨τ ≫ e.inv, by rw [← Category.assoc, hτ, Category.assoc, e.hom_inv_id, Category.comp_id]⟩
  have hfst : ∀ b, (pullback.fst r k).app _ (w b).1 = (z b).1 := fun b =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (fibreIsoOfIsPullback_inv_ι sq b) _) (z b)
  obtain ⟨σ, hσ, hσπ⟩ := IsFinalOver.exists_extension_vertices (π := π) (fun b => (w b).1) (𝟙 K)
    (fun b => (vertex_mem_fibre_iff π b _).1 (w b).2)
    fun _ _ _ => hπ.isFinalOver_of_isStronglyFinal_fibre (hw _)
  refine ⟨σ ≫ pullback.fst r k, ?_, fun b => ?_⟩
  · rw [Category.assoc, sq.w, ← Category.assoc, hσπ, Category.id_comp]
  · exact (congrArg ((pullback.fst r k).app _) (hσ b)).trans (hfst b)

open ChainFactorization in
/-- The simplicial set of actions on an algebra is a quasicategory. -/
theorem quasicategory_algebraActions {E V : SSet.{u}} (p : E ⟶ NFin.{u}) (q : V ⟶ NFin.{u})
    [InnerFibration q] (B : (FunTensor p q : SSet.{u}) _⦋0⦌) :
    Quasicategory (algebraActions p q B : SSet.{u}) := by
  have h := quasicategory_fibre_inf_fibre_pre (moduleInclusion E) (moduleInclusion E) q
    (homVertexEquiv _ NFin.{u} (smashProj moduleEnvelope p)) B.1 B.1
  rw [inf_assoc, inf_idem] at h
  have hle : algebraActions p q B = (fibre ((ihom _).map q)
      (homVertexEquiv _ NFin.{u} (smashProj moduleEnvelope p)) ⊓
      fibre ((pre (moduleInclusion E)).app V) B.1) ⊓ InfinityCat.fullSubcomplex _
        {x | ∀ (e : (nerve ModuleFamily.{u}) _⦋1⦌) (e' : E _⦋1⦌),
          IsCoCartesianEdge moduleEnvelope e → IsCoCartesianEdge p e' →
            IsCoCartesianEdge q (((homVertexEquiv _ V).symm x).app _ (e, e'))} :=
    inf_right_comm _ _ _
  rw [hle]
  exact quasicategory_inf_fullSubcomplex _ _

open ChainFactorization FactorizationHomology in
/-- If every algebra over unions of cubes has a centre, there is a family of centres that
depends functorially on equivalences of algebras. -/
theorem exists_centre_section {E V : SSet.{u}} (p : E ⟶ NFin.{u}) (q : V ⟶ NFin.{u})
    [IsSymmetricMonoidal q]
    (hZ : ∀ B : (FunTensor p q : SSet.{u}) _⦋0⦌,
      ∃ Z : (algebraActions p q B : SSet.{u}) _⦋0⦌, IsCentre p q B Z) :
    ∃ S : (InfinityCat.core (FunTensor p q : SSet.{u}) : SSet.{u}) ⟶
        (ihom (nerve ModuleFamily.{u} ⊗ E)).obj V,
      Subcomplex.range S ≤ FunBitensor moduleEnvelope p q ∧
        S ≫ (pre (moduleInclusion E)).app V =
          (InfinityCat.core _).ι ≫ (FunTensor p q).ι ∧
        ∀ B : (InfinityCat.core (FunTensor p q : SSet.{u}) : SSet.{u}) _⦋0⦌,
          ∃ h : S.app _ B ∈ (algebraActions p q B.1).obj _,
            IsCentre p q B.1 ⟨S.app _ B, h⟩ := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have hq := (IsSymmetricMonoidal.isCoCartesianFibration (p := q))
  have : KanComplex (InfinityCat.core (FunTensor p q : SSet.{u}) : SSet.{u}) :=
    kanComplex_core_of_innerHorns _
  let A₀ : Set (((ihom (nerve ModuleFamily.{u} ⊗ E)).obj V) _⦋0⦌) :=
    {x | ∀ (e : (nerve ModuleFamily.{u}) _⦋1⦌) (e' : E _⦋1⦌),
      IsCoCartesianEdge moduleEnvelope e → IsCoCartesianEdge p e' →
        IsCoCartesianEdge q (((homVertexEquiv _ V).symm x).app _ (e, e'))}
  let B₀ : Set (((ihom E).obj V) _⦋0⦌) :=
    {x | IsSymMonFunctor p q ((homVertexEquiv E V).symm x)}
  let i := moduleInclusion.{u} E
  have : Mono i :=
    ((SplitMono.mk (snd _ _) (lift_snd _ _) : SplitMono i)).mono
  have hi := moduleInclusion_comp_smashProj p
  have hAB : ∀ s ∈ A₀, (sections q (smashProj moduleEnvelope p)).obj (op ⦋0⦌) s →
      ((pre i).app V).app _ s ∈ B₀ := fun s hs hsec => by
    change IsSymMonFunctor p q _
    rw [homVertexEquiv_symm_pre_app]
    refine ⟨?_, fun e he => ?_⟩
    · rw [Category.assoc, ← homVertexEquiv_symm_map_app, (vertex_mem_fibre_iff _ _ _).1 hsec,
        Equiv.symm_apply_apply, hi]
    · have hc : IsCoCartesianEdge moduleEnvelope.{u}
          ((SSet.const (nerveEquiv.symm ModuleFamily.module.{u}) :
            E ⟶ nerve ModuleFamily.{u}).app _ e) := by
        refine (congrArg (IsCoCartesianEdge moduleEnvelope.{u}) ?_).mpr
          (isCoCartesianEdge_σ (p := moduleEnvelope.{u}) (innerFibration_nerveMap _)
            (nerveEquiv.symm ModuleFamily.module.{u}))
        exact congrArg (fun f => (nerve ModuleFamily.{u}).map (Quiver.Hom.op f) _)
          (Subsingleton.elim (α := (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌) _ _)
      exact hs _ e hc he
  have hA : ∀ x y, AreNaturallyEquivalentOver q ((homVertexEquiv _ V).symm x)
      ((homVertexEquiv _ V).symm y) → x ∈ A₀ → y ∈ A₀ := fun x y hxy hx e e' he he' =>
    (hxy.isCoCartesianEdge_app_iff hq (e, e')).1 (hx e e' he he')
  let k : (InfinityCat.core (FunTensor p q : SSet.{u}) : SSet.{u}) ⟶
      (fullSections q p B₀ : SSet.{u}) := (InfinityCat.core _).ι
  choose Z hZ' using hZ
  let r := SectionKan.restrict (q := q) (P := A₀) (Q := B₀) i hi hAB
  let z : ∀ b, (fibre r (k.app _ b) : SSet.{u}) _⦋0⦌ := fun b =>
    ⟨⟨(Z b.1).1, (Z b.1).2.1⟩, (vertex_mem_fibre_iff r _ _).2
      (Subtype.ext ((vertex_mem_fibre_iff _ _ _).1 (Z b.1).2.2))⟩
  have hz : ∀ b, IsStronglyFinal (z b) := fun b => by
    have := InfinityCat.SectionKan.quasicategory_fullSections q (smashProj moduleEnvelope p) A₀
    intro n σ hσ
    let g : (∂Δ[n + 1] : SSet.{u}) ⟶ (ihom (nerve ModuleFamily.{u} ⊗ E)).obj V :=
      σ ≫ (fibre r (k.app _ b)).ι ≫ (fullSections q _ A₀).ι
    have hg : Subcomplex.range g ≤ algebraActions p q b.1 := by
      refine le_inf ?_ (range_le_fibre _ _ _ ?_)
      · rintro Δ _ ⟨y, rfl⟩
        exact ((σ ≫ (fibre r (k.app _ b)).ι).app Δ y).2
      · simp only [g, Category.assoc]
        rw [← SectionKan.restrict_ι (q := q) (P := A₀) (Q := B₀) i hi hAB,
          ← Category.assoc (fibre r _).ι, fibre_ι_comp, ← Category.assoc, comp_const, const_comp]
        rfl
    have := quasicategory_algebraActions p q b.1
    obtain ⟨τ, hτ⟩ := (isStronglyFinal_iff_isHomTerminal (Z b.1)).2 (hZ' b.1) n
      (Subcomplex.lift g hg) (Subtype.ext (congrArg (fun y => y.1.1) hσ))
    have hτ' : Subcomplex.range (τ ≫ (algebraActions p q b.1).ι) ≤
        fullSections q (smashProj moduleEnvelope p) A₀ := by
      rintro Δ _ ⟨y, rfl⟩
      exact (τ.app Δ y).2.1
    refine ⟨Subcomplex.lift (Subcomplex.lift _ hτ') (range_le_fibre r _ _ ?_), ?_⟩
    · rw [← cancel_mono (fullSections q p B₀).ι, Category.assoc, SectionKan.restrict_ι,
        ← Category.assoc, Subcomplex.lift_ι, Category.assoc, const_comp]
      exact (congrArg (τ ≫ ·) ((congrArg (Subcomplex.homOfLE (inf_le_right :
        algebraActions p q b.1 ≤ _) ≫ ·) (fibre_ι_comp _ _)).trans (comp_const _ _))).trans
          (comp_const _ _)
    · ext Δ y
      refine Subtype.ext (Subtype.ext ?_)
      exact congrArg (fun φ : (∂Δ[n + 1] : SSet.{u}) ⟶ (algebraActions p q b.1 : SSet.{u}) =>
        (φ.app Δ y).1) hτ
  obtain ⟨s, hs, hsb⟩ := exists_section_fibrewise_final i hi hAB hA k z hz
  refine ⟨s ≫ (fullSections q _ A₀).ι, ?_, ?_, fun b => ?_⟩
  · rintro Δ _ ⟨y, rfl⟩
    exact (s.app Δ y).2
  · rw [Category.assoc, ← SectionKan.restrict_ι (q := q) (P := A₀) (Q := B₀) i hi hAB,
      ← Category.assoc, hs]
    rfl
  · have h1 : (s ≫ (fullSections q _ A₀).ι).app _ b = (Z b.1).1 := congrArg Subtype.val (hsb b)
    refine ⟨h1 ▸ (Z b.1).2, ?_⟩
    have h2 : (⟨_, h1 ▸ (Z b.1).2⟩ : (algebraActions p q b.1 : SSet.{u}) _⦋0⦌) = Z b.1 :=
      Subtype.ext h1
    rw [h2]
    exact hZ' b.1

end FieldTheoryResults.DefectTriple

end
