import Canon.Bridge.Proofs.InfinityCat.Presheaves.InitialUniversal
import Canon.Bridge.Proofs.InfinityCat.Presheaves.UniversalArrowTransport
import Canon.Lemmas.InfinityCat.AdjunctionUnit
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.UniversalArrowEdges

/-!
# Composites of universal arrows

Universality of an arrow depends on its class alone.  A composite of a universal arrow to `G`
with the image of an arrow to `H` is universal to `H ≫ G` exactly when the second arrow is
universal, as the comparison maps compose.

## Main results

* `InfinityCat.IsUniversalArrow.congr_homMk`
* `InfinityCat.IsUniversalArrow.comp_of_compStruct`, `InfinityCat.IsUniversalArrow.of_comp`
* `InfinityCat.isUniversalArrow_id`: identities are universal arrows to the identity functor.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

open MapSpace

variable {B C D : SSet.{u}} [SSet.Quasicategory B] [SSet.Quasicategory C] [SSet.Quasicategory D]

/-- Universality depends on the class of an arrow alone. -/
theorem IsUniversalArrow.congr_homMk {G : D ⟶ C} {c : C _⦋0⦌} {d : D _⦋0⦌}
    {e e' : Edge c (G.app _ d)} (he : IsUniversalArrow G e)
    (h : Truncated.HomotopyCategory.homMk e.toTruncated =
      Truncated.HomotopyCategory.homMk e'.toTruncated) :
    IsUniversalArrow G e' := by
  have hid : (Edge.id d).map G = Edge.id (G.app _ d) := Edge.map_id _ _
  have s : Nonempty (Edge.CompStruct e ((Edge.id d).map G) e') := by
    rw [hid, TwoCells.nonempty_compStruct_iff, ← h]
    exact (congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id (V := (truncation 2).obj C)
      (G.app _ d))).trans (Category.comp_id _)
  exact IsUniversalArrow.of_compStruct s.some (isInvertibleEdge_id _) he

omit [SSet.Quasicategory C] [SSet.Quasicategory D] in
/-- Universality depends on the edge alone. -/
theorem IsUniversalArrow.of_edge_eq {G : D ⟶ C} {c : C _⦋0⦌} {d d' : D _⦋0⦌}
    {e : Edge c (G.app _ d)} {e' : Edge c (G.app _ d')} (he : IsUniversalArrow G e)
    (hd : d' = d) (h : e'.edge = e.edge) : IsUniversalArrow G e' := by
  subst hd
  rwa [Edge.ext h]

/-- Two homotopy equivalences of mapping spaces compose to one. -/
theorem MapSpace.isHomotopyEquivalence_comp {a b : B _⦋0⦌} {a' b' : C _⦋0⦌} {a'' b'' : D _⦋0⦌}
    {f : SSet.mapSpace B a b ⟶ SSet.mapSpace C a' b'}
    {g : SSet.mapSpace C a' b' ⟶ SSet.mapSpace D a'' b''}
    (hf : InfinityFoundations.IsHomotopyEquivalence f)
    (hg : InfinityFoundations.IsHomotopyEquivalence g) :
    InfinityFoundations.IsHomotopyEquivalence (f ≫ g) := by
  obtain ⟨q, hq, hq'⟩ := (isHomotopyEquivalence_iff f).1 hf
  obtain ⟨r, hr, hr'⟩ := (isHomotopyEquivalence_iff g).1 hg
  refine (isHomotopyEquivalence_iff _).2 ⟨r ≫ q, ?_, ?_⟩
  · refine Eq.trans ?_ hq
    simpa only [Category.assoc, Category.comp_id, Category.id_comp] using
      cls_comp_eq (comp_cls_eq hr f) q
  · refine Eq.trans ?_ hr'
    simpa only [Category.assoc, Category.comp_id, Category.id_comp] using
      cls_comp_eq (comp_cls_eq hq' r) g

variable {G : D ⟶ C} {H : B ⟶ D} {c : C _⦋0⦌} {d : D _⦋0⦌} {b : B _⦋0⦌}
  {e₁ : Edge c (G.app _ d)} {e₂ : Edge d (H.app _ b)} {e : Edge c ((H ≫ G).app _ b)}

omit [SSet.Quasicategory B] in
/-- Comparison maps compose. -/
theorem IsComparisonMap.comp (s : Edge.CompStruct e₁ (e₂.map G) e) {y : B _⦋0⦌}
    {φ₁ : SSet.mapSpace D d (H.app _ y) ⟶ SSet.mapSpace C c (G.app _ (H.app _ y))}
    (h₁ : IsComparisonMap G e₁ (H.app _ y) φ₁)
    {φ₂ : SSet.mapSpace B b y ⟶ SSet.mapSpace D d (H.app _ y)}
    (h₂ : IsComparisonMap H e₂ y φ₂) :
    IsComparisonMap (H ≫ G) e y (φ₂ ≫ φ₁) := by
  refine (isComparisonMap_iff _).2 ?_
  have k := (isComparisonMap_iff φ₂).1 h₂
  have k' : edgeCls (e₂.map G) (SSet.mapSpace B b y) ≫ imageCls (H ≫ G) (𝟙 _) =
      imageCls G φ₂ := by
    refine MapEdge.cls_comp_cls_map k G ?_ ?_ rfl _ _ _ _ _ _
    · rw [Category.assoc, SSet.yonedaEquiv_symm_comp]
      rfl
    · rw [Category.assoc]
  have hs : edgeCls e₁ (SSet.mapSpace B b y) ≫ edgeCls (e₂.map G) _ = edgeCls e _ :=
    edgeCls_comp s
  exact ((congrArg (· ≫ imageCls (H ≫ G) (𝟙 (SSet.mapSpace B b y))) hs).symm.trans
    (Category.assoc _ _ _)).trans ((congrArg (edgeCls e₁ _ ≫ ·) k').trans (h₁.cls_comp φ₂))

/-- **Composites of universal arrows are universal.** -/
theorem IsUniversalArrow.comp_of_compStruct (h₁ : IsUniversalArrow G e₁)
    (h₂ : IsUniversalArrow H e₂) (s : Edge.CompStruct e₁ (e₂.map G) e) :
    IsUniversalArrow (H ≫ G) e := by
  intro y
  obtain ⟨φ₁, hφ₁, k₁⟩ := h₁ (H.app _ y)
  obtain ⟨φ₂, hφ₂, k₂⟩ := h₂ y
  exact ⟨φ₂ ≫ φ₁, IsComparisonMap.comp s hφ₁ hφ₂, MapSpace.isHomotopyEquivalence_comp k₂ k₁⟩

/-- **Cancellation of universal arrows.** -/
theorem IsUniversalArrow.of_comp (h₁ : IsUniversalArrow G e₁)
    (h : IsUniversalArrow (H ≫ G) e) (s : Edge.CompStruct e₁ (e₂.map G) e) :
    IsUniversalArrow H e₂ := by
  intro y
  obtain ⟨φ₁, hφ₁, k₁⟩ := h₁ (H.app _ y)
  obtain ⟨φ₂, hφ₂⟩ := exists_isComparisonMap (G := H) e₂ y
  exact ⟨φ₂, hφ₂, MapSpace.isHomotopyEquivalence_of_comp φ₂ φ₁ k₁
    (h.isHomotopyEquivalence (IsComparisonMap.comp s hφ₁ hφ₂))⟩

/-- Identities are universal arrows to the identity functor. -/
theorem isUniversalArrow_id (c : C _⦋0⦌) :
    IsUniversalArrow (𝟙 C) (Edge.id c : Edge c ((𝟙 C : C ⟶ C).app _ c)) := fun y => by
  refine ⟨𝟙 _, (isComparisonMap_iff _).2 ?_, (InfinityCat.MapSpace.isHomotopyEquivalence_iff _).2
    ⟨𝟙 _, by rw [Category.comp_id], by rw [Category.comp_id]⟩⟩
  refine (congrArg (· ≫ _) (edgeCls_id _)).trans ((Category.id_comp _).trans ?_)
  simp only [imageCls, Category.comp_id]
  rfl

end InfinityCat
