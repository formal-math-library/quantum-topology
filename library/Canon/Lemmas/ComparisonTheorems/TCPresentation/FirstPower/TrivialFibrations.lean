/-
Tensor products along trivial fibrations.
-/
import Canon.InfinityCat.RelativeTensor
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.CompositeTrivialFibration
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.Monadicity.InvertibleArrows
import Canon.Lemmas.InfinityCat.Straightening.ExtensionAlong
import Canon.Lemmas.InfinityCat.Transport.TrivialFibrationLift
import Canon.Lemmas.FurtherNotions.SelfModule.ChangeOfAlgebra

/-!
# Tensor products along trivial fibrations

Let `φ : C' ⟶ C` be a trivial fibration.  If `p : C ⟶ N((Δⁿ)ᵒᵖ)` has `n` compatible tensor products,
then so has `φ ≫ p`, and if the tensor products of `p` have good relative tensor products, then so
have those of `φ ≫ p`.

## Main results

* `ComparisonTheorems.TCPresentation.isDeltaMonoidal_comp_of_rlp`
* `ComparisonTheorems.TCPresentation.hasGoodRelativeTensorProducts_comp_of_rlp`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace ComparisonTheorems.TCPresentation

open InfinityCat

section Associated

variable {X X' S : SSet.{u}} {φ : X' ⟶ X} (hφ : (MorphismProperty.monomorphisms SSet.{u}).rlp φ)
  {p : X ⟶ S} {s t : S _⦋0⦌} {f : Edge s t}

/-- The component at a vertex of a homotopy restricted along a map. -/
theorem lift_const_whiskerRight {K L Y : SSet.{u}} (g : K ⟶ L) (h : L ⊗ Δ[1] ⟶ Y) (k : K _⦋0⦌) :
    lift (SSet.const k) (𝟙 Δ[1]) ≫ g ▷ Δ[1] ≫ h = lift (SSet.const (g.app _ k)) (𝟙 Δ[1]) ≫ h := by
  rw [lift_whiskerRight_assoc, const_comp]

include hφ

/-- A functor associated to an edge lifts along a trivial fibration. -/
theorem exists_isAssociatedFunctor_lift {F : (fibre p s : SSet.{u}) ⟶ fibre p t}
    (hF : IsAssociatedFunctor p f F) :
    ∃ F' : (fibre (φ ≫ p) s : SSet.{u}) ⟶ fibre (φ ≫ p) t, IsAssociatedFunctor (φ ≫ p) f F' ∧
      F' ≫ fibreComp φ p t = fibreComp φ p s ≫ F := by
  obtain ⟨h, ⟨hb, hc⟩, h₀, h₁⟩ := hF
  have : Mono (ι₀ : (fibre (φ ≫ p) s : SSet.{u}) ⟶ _ ⊗ Δ[1]) := mono_of_mono_fac (ι₀_fst _)
  obtain ⟨H, H₀, H₁⟩ := exists_lift_of_rlp_mono hφ ι₀ (fibre (φ ≫ p) s).ι
    (fibreComp φ p s ▷ Δ[1] ≫ h) (by rw [ι₀_comp_assoc, h₀]; rfl)
  have e₁ : (ι₁ ≫ H) ≫ φ = fibreComp φ p s ≫ F ≫ (fibre p t).ι := by
    rw [Category.assoc, H₁, ι₁_comp_assoc, h₁]
  let F' : (fibre (φ ≫ p) s : SSet.{u}) ⟶ fibre (φ ≫ p) t := Subcomplex.lift (ι₁ ≫ H)
    (range_le_fibre _ _ _ (by
      rw [← Category.assoc, e₁, Category.assoc, Category.assoc, fibre_ι_comp, comp_const,
        comp_const]))
  refine ⟨F', ⟨H, ⟨?_, fun k => (isCoCartesianEdge_comp_iff_of_rlp hφ p _).2 ?_⟩, H₀,
    (Subcomplex.lift_ι _ _).symm⟩, (cancel_mono (fibre p t).ι).1 ?_⟩
  · rw [← Category.assoc, H₁, Category.assoc, hb, whiskerRight_snd_assoc]
  · rw [← SSet.yonedaEquiv_comp, Category.assoc, H₁, lift_const_whiskerRight]
    exact hc _
  · exact (Category.assoc _ _ _).trans ((Category.assoc F' _ φ).symm.trans
      ((congrArg (· ≫ φ) (Subcomplex.lift_ι _ _)).trans (e₁.trans (Category.assoc _ _ _).symm)))

/-- A functor associated to an edge, restricted to a section of the fibre, is associated to the edge
below a trivial fibration. -/
theorem isAssociatedFunctor_push {F : (fibre (φ ≫ p) s : SSet.{u}) ⟶ fibre (φ ≫ p) t}
    (hF : IsAssociatedFunctor (φ ≫ p) f F) {r : (fibre p s : SSet.{u}) ⟶ fibre (φ ≫ p) s}
    (hr : r ≫ fibreComp φ p s = 𝟙 _) : IsAssociatedFunctor p f (r ≫ F ≫ fibreComp φ p t) := by
  obtain ⟨h, ⟨hb, hc⟩, h₀, h₁⟩ := hF
  refine ⟨r ▷ Δ[1] ≫ h ≫ φ, ⟨?_, fun k => ?_⟩, ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, hb, whiskerRight_snd_assoc]
  · rw [lift_const_whiskerRight, ← Category.assoc, SSet.yonedaEquiv_comp]
    exact (isCoCartesianEdge_comp_iff_of_rlp hφ p _).1 (hc _)
  · rw [ι₀_comp_assoc, ← Category.assoc ι₀, h₀]
    exact (Category.assoc r (fibreComp φ p s) (fibre p s).ι).symm.trans
      ((congrArg (· ≫ (fibre p s).ι) hr).trans (Category.id_comp _))
  · rw [ι₁_comp_assoc, ← Category.assoc ι₁, h₁, Category.assoc, Category.assoc, Category.assoc]
    rfl

end Associated

/-- Compatible tensor products lift along a trivial fibration. -/
theorem isDeltaMonoidal_comp_of_rlp {n : ℕ} {C C' : SSet.{u}} {φ : C' ⟶ C}
    (hφ : (MorphismProperty.monomorphisms SSet.{u}).rlp φ) {p : C ⟶ NDelta.{u} n}
    (hp : IsDeltaMonoidal n p) : IsDeltaMonoidal n (φ ≫ p) := by
  refine ⟨Straightening.isCoCartesianFibration_comp_of_rlp hφ hp.isCoCartesianFibration,
    fun I => ?_⟩
  obtain ⟨F, hF, hE⟩ := hp.segal I
  choose F' hF' hw using fun c => exists_isAssociatedFunctor_lift hφ (hF c)
  refine ⟨F', hF', ?_⟩
  have := hE.1
  have := hE.2.1
  have hb : IsEquivalence (Limits.Pi.map fun _ : DeltaN.Cell I =>
      fibreComp φ p (NDelta.corolla n)) := FurtherNotions.isEquivalence_of_rlp
    (MorphismProperty.limMap _ fun _ => rlp_fibreComp hφ p _)
  refine hb.of_comp_right ?_
  have e : Pi.lift F' ≫ (Limits.Pi.map fun _ => fibreComp φ p (NDelta.corolla n)) =
      fibreComp φ p (NDelta.pt I) ≫ Pi.lift F := by
    refine Pi.hom_ext _ _ fun c => ?_
    simp [hw c]
  exact e ▸ (FurtherNotions.isEquivalence_of_rlp (rlp_fibreComp hφ p _)).comp hE

/-- A section of an equivalence is an inverse. -/
theorem areNaturallyEquivalent_comp_section {X Y : SSet.{u}} {a : X ⟶ Y} (ha : IsEquivalence a)
    {s : Y ⟶ X} (hs : s ≫ a = 𝟙 Y) : AreNaturallyEquivalent (a ≫ s) (𝟙 X) := by
  obtain ⟨hX, -, G, h, -⟩ := ha
  have e := h.comp_left (a ≫ s)
  rw [Category.comp_id, Category.assoc, reassoc_of% hs] at e
  exact e.trans h.symm

section Good

variable {D D' : SSet.{u}} {ψ : D' ⟶ D} {r : D ⟶ NDelta.{u} 1}

/-- A tensor product of two functors upstairs of a trivial fibration gives one downstairs. -/
theorem exists_isBinaryTensor_push (hψ : (MorphismProperty.monomorphisms SSet.{u}).rlp ψ)
    [InnerFibration r]
    {A' B' T' : (deltaUnderlying 1 (ψ ≫ r) : SSet.{u}) ⟶ deltaUnderlying 1 (ψ ≫ r)}
    (h : IsBinaryTensor (ψ ≫ r) A' B' T')
    (s : (deltaUnderlying 1 r : SSet.{u}) ⟶ deltaUnderlying 1 (ψ ≫ r)) :
    ∃ T, IsBinaryTensor r (s ≫ A' ≫ fibreComp ψ r (NDelta.corolla 1))
        (s ≫ B' ≫ fibreComp ψ r (NDelta.corolla 1)) T ∧
      AreNaturallyEquivalent (s ≫ T' ≫ fibreComp ψ r (NDelta.corolla 1)) T := by
  obtain ⟨F, T, L, hF, hT, rfl, hA, hB⟩ := h
  let a := fibreComp ψ r (NDelta.corolla 1)
  let b := fibreComp ψ r (NDelta.pt DeltaN.two)
  have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve _))
  obtain ⟨l, hl⟩ := exists_section_of_trivialFibrations (rlp_fibreComp hψ r (NDelta.pt DeltaN.two))
  have hb := areNaturallyEquivalent_comp_section
    (FurtherNotions.isEquivalence_of_rlp (rlp_fibreComp hψ r (NDelta.pt DeltaN.two))) hl
  have key (G : (fibre (ψ ≫ r) (NDelta.pt DeltaN.two) : SSet.{u}) ⟶ deltaUnderlying 1 (ψ ≫ r)) :
      AreNaturallyEquivalent ((s ≫ L ≫ b) ≫ l ≫ G ≫ a) (s ≫ (L ≫ G) ≫ a) := by
    have e := (hb.comp_right (G ≫ a)).comp_left (s ≫ L)
    simpa only [Category.assoc, Category.id_comp] using e
  refine ⟨_, ⟨fun i => l ≫ F i ≫ a, l ≫ T ≫ a, s ≫ L ≫ b, fun i =>
    isAssociatedFunctor_push hψ (hF i) hl, isAssociatedFunctor_push hψ hT hl, rfl, ?_, ?_⟩,
    (key T).symm⟩
  · exact (key (F 0)).trans ((hA.comp_right a).comp_left s)
  · exact (key (F 1)).trans ((hB.comp_right a).comp_left s)

/-- Good relative tensor products lift along a trivial fibration. -/
theorem hasGoodRelativeTensorProducts_comp_of_rlp
    (hψ : (MorphismProperty.monomorphisms SSet.{u}).rlp ψ) (h : HasGoodRelativeTensorProducts r) :
    HasGoodRelativeTensorProducts (ψ ≫ r) := by
  obtain ⟨hr, hgood⟩ := h
  have := hr.isCoCartesianFibration.1
  have hr' := isDeltaMonoidal_comp_of_rlp hψ hr
  have := hr'.isCoCartesianFibration.1
  have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve _))
  let a := fibreComp ψ r (NDelta.corolla 1)
  have ha : (MorphismProperty.monomorphisms SSet.{u}).rlp a := rlp_fibreComp hψ r _
  obtain ⟨s, hs⟩ := exists_section_of_trivialFibrations ha
  have has := areNaturallyEquivalent_comp_section (FurtherNotions.isEquivalence_of_rlp ha) hs
  refine ⟨hr', fun A d G hA hG hGA hGd => ?_⟩
  obtain ⟨⟨h, x, hd, hx⟩, hpres⟩ := hgood (A ≫ ψ) (d ≫ a) (G ≫ ψ)
    ((isDeltaAlg_comp_iff_of_rlp hψ r _ A).1 hA) ((isActivePushforward_comp_iff_of_rlp hψ r G).1 hG)
    (by rw [← Category.assoc, hGA, Category.assoc]) (by rw [← Category.assoc, hGd]; rfl)
  refine ⟨?_, fun c y z T hc hcy hT => ?_⟩
  · obtain ⟨x, rfl⟩ := exists_vertex_app_eq_of_rlp ha x
    obtain ⟨h', h₀, h₁, rfl⟩ := exists_cocone_lift_of_trivialFibrations ha hd hx.1
    exact ⟨h', x, h₀, (isColimitCocone_comp_iff_of_trivialFibration ha h₁).1 hx⟩
  · have key {P Q : (deltaUnderlying 1 (ψ ≫ r) : SSet.{u}) ⟶ deltaUnderlying 1 (ψ ≫ r)}
        (h : IsBinaryTensor (ψ ≫ r) P Q T) (hP : ∀ T', IsBinaryTensor r (s ≫ P ≫ a) (s ≫ Q ≫ a) T' →
          IsColimitCocone ((c ≫ a) ≫ T') (T'.app _ (a.app _ y))) :
        IsColimitCocone (c ≫ T) (T.app _ y) := by
      obtain ⟨T', hT', e⟩ := exists_isBinaryTensor_push hψ h s
      have e' : AreNaturallyEquivalent (a ≫ T') (T ≫ a) := by
        refine (e.symm.comp_left a).trans ?_
        simpa only [Category.assoc, Category.id_comp] using has.comp_right (T ≫ a)
      have h' := (IsColimitCocone.comp_iff_of_areNaturallyEquivalent e' hcy.1).1
        (by rw [← Category.assoc]; exact hP T' hT')
      refine (isColimitCocone_comp_iff_of_trivialFibration ha ?_).1
        ((Category.assoc c T a).symm ▸ h')
      rw [← Category.assoc, hcy.1, const_comp]
    have hca := (isColimitCocone_comp_iff_of_trivialFibration ha hcy.1).2 hcy
    have e₁ : s ≫ 𝟙 _ ≫ a = 𝟙 _ := by rw [Category.id_comp, hs]
    have e₂ : s ≫ const z ≫ a = const (a.app _ z) := by rw [const_comp, comp_const]
    rcases hT with hT | hT
    · exact key hT fun T' h => hpres _ _ (a.app _ z) T' (by rw [← Category.assoc, hc]) hca
        (Or.inl (e₂ ▸ e₁ ▸ h))
    · exact key hT fun T' h => hpres _ _ (a.app _ z) T' (by rw [← Category.assoc, hc]) hca
        (Or.inr (e₁ ▸ e₂ ▸ h))

end Good

end ComparisonTheorems.TCPresentation
