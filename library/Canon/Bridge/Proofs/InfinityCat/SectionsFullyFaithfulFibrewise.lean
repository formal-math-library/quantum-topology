import Canon.Bridge.Proofs.InfinityCat.Equivalence.FullyFaithful
import Canon.InfinityCat.LinearFunctors
import Canon.Lemmas.FoundationalLemmas.FullyFaithful.MapSpaceComparison
import Canon.Lemmas.InfinityCat.AssociatedEdge
import Canon.Lemmas.InfinityCat.CoreflectionRestrictionAdjoint
import Canon.Lemmas.InfinityCat.FullInclusionFullyFaithful
import Canon.Lemmas.InfinityCat.FullSubfamily
import Canon.Lemmas.InfinityCat.LeftAdjointImageTransfer
import Canon.Lemmas.InfinityCat.Monadicity.ComparisonCriterion

/-!
# Fibrewise fully faithful maps are fully faithful on coCartesian sections

Let `F : X ⟶ Y` be a map of coCartesian fibrations over `B` that preserves coCartesian edges and
is fully faithful on every fibre.  The vertices of `Y` isomorphic in their fibres to values of
`F` are closed under the ends of coCartesian edges, so `F` is, fibre by fibre, an equivalence
onto a full subfamily, and therefore is fully faithful on coCartesian sections.

## Main results

* `InfinityCat.isFullyFaithful_coCartesianSections_map_of_fibrewise`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open FoundationalLemmas.FullyFaithful (isFullyFaithful_iff_infinityCat)

noncomputable section

namespace InfinityCat

variable {X Y B K T : SSet.{u}} {q : Y ⟶ B} {F : X ⟶ Y}

/-- The vertices isomorphic in their fibres to values of a map over the base. -/
def fibrewiseImage (q : Y ⟶ B) (F : X ⟶ Y) : Set (Y _⦋0⦌) :=
  {y | ∃ (s : B _⦋0⦌) (y' : (fibre q s : SSet.{u}) _⦋0⦌)
    (x : (fibre (F ≫ q) s : SSet.{u}) _⦋0⦌),
    y'.1 = y ∧ (fibre q s : SSet.{u}).VertexIso ((fibreMap F rfl s).app _ x) y'}

/-- The fibrewise image of a map preserving coCartesian edges is pushforward closed. -/
theorem isPushforwardClosed_fibrewiseImage [Quasicategory B] (hq : IsCoCartesianFibration q)
    (hp : IsCoCartesianFibration (F ≫ q))
    (hF : ∀ e, IsCoCartesianEdge (F ≫ q) e → IsCoCartesianEdge q (F.app _ e)) :
    IsPushforwardClosed q (fibrewiseImage q F) := by
  rintro e he ⟨s, y', x, hy, hi⟩
  let f : Edge s (B.δ 0 (q.app _ e)) := Edge.mk (q.app _ e)
    ((δ_naturality_apply q 1 e).symm.trans ((congrArg (q.app _) hy.symm).trans
      ((vertex_mem_fibre_iff _ _ _).1 y'.2))) rfl
  obtain ⟨e', hs', hq', hc'⟩ := hp.2 x.1 f.edge
    (f.src_eq.trans ((vertex_mem_fibre_iff _ _ _).1 x.2).symm)
  let z : (fibre q (B.δ 0 (q.app _ e)) : SSet.{u}) _⦋0⦌ :=
    ⟨Y.δ 0 e, (vertex_mem_fibre_iff _ _ _).2 (δ_naturality_apply q 0 e)⟩
  let w : (fibre (F ≫ q) (B.δ 0 (q.app _ e)) : SSet.{u}) _⦋0⦌ :=
    ⟨X.δ 0 e', (vertex_mem_fibre_iff _ _ _).2
      ((δ_naturality_apply (F ≫ q) 0 e').trans (congrArg (B.δ 0) hq'))⟩
  refine ⟨_, z, w, rfl, ?_⟩
  obtain ⟨G, hG⟩ := hq.exists_isAssociatedFunctor f
  have h₁ := vertexIso_app_of_isCoCartesianEdge hq hG (x := y') (y := z) he hy.symm rfl rfl
  have h₂ := vertexIso_app_of_isCoCartesianEdge hq hG (x := (fibreMap F rfl s).app _ x)
    (y := (fibreMap F rfl _).app _ w) (hF e' hc')
    ((δ_naturality_apply F 1 e').symm.trans (congrArg (F.app _) hs'))
    (δ_naturality_apply F 0 e').symm hq'
  obtain ⟨i⟩ := h₁
  obtain ⟨i₂⟩ := h₂
  obtain ⟨m⟩ := nonempty_hoIso_map G hi
  exact ⟨i₂.symm ≪≫ m ≪≫ i⟩

/-- **A fibrewise fully faithful map is fully faithful on coCartesian sections.** -/
theorem isFullyFaithful_coCartesianSections_map_of_fibrewise [Quasicategory B] [Quasicategory T]
    {g : K ⊗ T ⟶ B} (hq : IsCoCartesianFibration q) (hp : IsCoCartesianFibration (F ≫ q))
    (hF : ∀ e, IsCoCartesianEdge (F ≫ q) e → IsCoCartesianEdge q (F.app _ e))
    (hff : ∀ s, IsFullyFaithful (fibreMap F (rfl : F ≫ q = F ≫ q) s))
    {Φ : (coCartesianSections (F ≫ q) g : SSet.{u}) ⟶ coCartesianSections q g}
    (hΦ : Φ ≫ (coCartesianSections q g).ι =
      (coCartesianSections (F ≫ q) g).ι ≫ (ihom K).map F ▷ T) :
    IsFullyFaithful Φ := by
  have := hq.1
  have := hp.1
  have hfib : ∀ s, IsEquivalenceBetween (fibreMap F (rfl : F ≫ q = F ≫ q) s)
      {x | x.1 ∈ (Set.univ : Set (X _⦋0⦌))} {y | y.1 ∈ fibrewiseImage q F} := fun s => by
    let S : Set ((fibre (F ≫ q) s : SSet.{u}) _⦋0⦌) := {x | x.1 ∈ (Set.univ : Set (X _⦋0⦌))}
    let Q : Set ((fibre q s : SSet.{u}) _⦋0⦌) := {y | y.1 ∈ fibrewiseImage q F}
    let M := fibreMap F (rfl : F ≫ q = F ≫ q) s
    have hM : ∀ x, M.app _ x ∈ Q := fun x => ⟨s, M.app _ x, x, rfl, ⟨Iso.refl _⟩⟩
    let G : (fullSubcomplex (fibre (F ≫ q) s : SSet.{u}) S : SSet.{u}) ⟶
        (fullSubcomplex (fibre q s : SSet.{u}) Q : SSet.{u}) :=
      Subcomplex.lift ((fullSubcomplex _ S).ι ≫ M) (range_le_fullSubcomplex _ fun x => hM _)
    have := quasicategory_fullSubcomplex S
    have := quasicategory_fullSubcomplex Q
    refine ⟨G, rfl, isEquivalence_of_isFullyFaithful_of_essSurj ?_ fun d => ?_⟩
    · have := quasicategory_fibre q s
      have := quasicategory_fibre (F ≫ q) s
      refine (isFullyFaithful_iff_infinityCat G).1 (isFullyFaithful_of_comp_fullInclusion
        (isFullInclusion_infinityCat_fullSubcomplex Q) ((isFullyFaithful_iff_infinityCat _).2 ?_))
      show IsFullyFaithful ((fullSubcomplex _ S).ι ≫ M)
      exact isFullyFaithful_comp_of_quasicategory (isFullyFaithful_fullSubcomplex_ι S) (hff s)
    obtain ⟨s', y', x, hy, hi⟩ := (vertex_mem_fullSubcomplex_iff (P := Q) _).1 d.2
    obtain rfl : s' = s := ((vertex_mem_fibre_iff _ _ _).1 y'.2).symm.trans
      ((congrArg (q.app _) hy).trans ((vertex_mem_fibre_iff _ _ _).1 d.1.2))
    obtain rfl : y' = d.1 := Subtype.ext hy
    let c : (fullSubcomplex (fibre (F ≫ q) s' : SSet.{u}) S : SSet.{u}) _⦋0⦌ :=
      ⟨x, (vertex_mem_fullSubcomplex_iff (P := S) _).2 trivial⟩
    obtain ⟨i⟩ := vertexIso_fullSubcomplex (a := G.app _ c) (b := d) hi
    obtain ⟨e, he⟩ := exists_isInvertibleEdge_of_iso i
    exact ⟨c, e, he⟩
  obtain ⟨G, hG, hGe⟩ := isEquivalenceBetween_coCartesianSections_map hq hp
    (fun e he _ => hF e he)
    (fun _ _ _ => Set.mem_univ _) (isPushforwardClosed_fibrewiseImage hq hp hF) hfib hΦ
  have := quasicategory_coCartesianSections_of_innerFibration (F ≫ q) g
  have := quasicategory_coCartesianSections_of_innerFibration q g
  let P : Set ((coCartesianSections (F ≫ q) g : SSet.{u}) _⦋0⦌) :=
    sectionsWithValues (F ≫ q) g Set.univ
  have hP : ∀ z, z ∈ P := fun z k => Set.mem_univ _
  let l : (coCartesianSections (F ≫ q) g : SSet.{u}) ⟶ (fullSubcomplex _ P : SSet.{u}) :=
    Subcomplex.lift (𝟙 _) (range_le_fullSubcomplex _ hP)
  have := quasicategory_fullSubcomplex P
  have := quasicategory_fullSubcomplex (X := (coCartesianSections q g : SSet.{u}))
    (sectionsWithValues q g (fibrewiseImage q F))
  have : IsIso l := ⟨(fullSubcomplex _ P).ι, Subcomplex.lift_ι _ _, by
    rw [← cancel_mono (fullSubcomplex _ P).ι, Category.assoc, Subcomplex.lift_ι, Category.id_comp,
      Category.comp_id]⟩
  have hΦ' : Φ = l ≫ G ≫ (fullSubcomplex _ _).ι :=
    ((congrArg (· ≫ Φ) (Subcomplex.lift_ι _ _)).trans (Category.id_comp Φ)).symm.trans
      ((Category.assoc _ _ _).trans (congrArg (l ≫ ·) hG.symm))
  rw [hΦ']
  exact isFullyFaithful_comp_of_quasicategory (isEquivalence_of_isIso_map l).isFullyFaithful
    (isFullyFaithful_comp_of_quasicategory hGe.isFullyFaithful
      (isFullyFaithful_fullSubcomplex_ι _))

/-- A fibrewise fully faithful map of coCartesian fibrations preserving coCartesian edges acts
fully faithfully on coCartesian sections. -/
theorem exists_isFullyFaithful_coCartesianSections_map [Quasicategory B] [Quasicategory T]
    {g : K ⊗ T ⟶ B} {p : X ⟶ B} (h : F ≫ q = p) (hq : IsCoCartesianFibration q)
    (hp : IsCoCartesianFibration p)
    (hF : ∀ e, IsCoCartesianEdge p e → IsCoCartesianEdge q (F.app _ e))
    (hff : ∀ s, IsFullyFaithful (fibreMap F h s)) :
    ∃ Φ : (coCartesianSections p g : SSet.{u}) ⟶ coCartesianSections q g,
      Φ ≫ (coCartesianSections q g).ι = (coCartesianSections p g).ι ≫ (ihom K).map F ▷ T ∧
        IsFullyFaithful Φ := by
  subst h
  obtain ⟨Φ, hΦ⟩ := exists_coCartesianSections_map (g := g) hF
  exact ⟨Φ, hΦ, isFullyFaithful_coCartesianSections_map_of_fibrewise hq hp hF hff hΦ⟩

end InfinityCat

end
