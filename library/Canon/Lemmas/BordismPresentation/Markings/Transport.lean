/-
Homeomorphisms act on the complex of markings; moves lift to given representatives.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.Equivariance
import Canon.Lemmas.BordismPresentation.Markings.Components
import Canon.Lemmas.Surface.PointPush.IsotopyOrientation

/-!
# Transport of moves and their lifts

An orientation-preserving homeomorphism fixing the boundary carries adapted sets, agreement
outside them and moves to the same.  Isotopic markings differ by such a homeomorphism
isotopic to the identity, so a move out of a class starts at any representative.

## Main results

* `BordismPresentation.Markings.mem_homeoGroup_of_isotopic`
* `BordismPresentation.Markings.agreeOutside_imageMarking`
* `BordismPresentation.Markings.exists_imageMarking_eq`
* `BordismPresentation.Markings.exists_agreeOutside_of_adj`
-/

open scoped Manifold ContDiff
open Set Surface

noncomputable section

namespace BordismPresentation.Markings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {X : ESurface I S} {M M' M'' : Marking X} {U : Set S}

/-- A marking agrees with itself outside every adapted set. -/
theorem agreeOutside_refl (h : M.IsAdapted U) : Marking.AgreeOutside U M M :=
  ⟨h, h, rfl, rfl, rfl⟩

/-- Agreement outside is symmetric. -/
theorem agreeOutside_symm (h : Marking.AgreeOutside U M M') : Marking.AgreeOutside U M' M :=
  ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.1.symm, h.2.2.2.2.symm⟩

/-- Agreement outside is transitive. -/
theorem agreeOutside_trans (h : Marking.AgreeOutside U M M')
    (h' : Marking.AgreeOutside U M' M'') : Marking.AgreeOutside U M M'' :=
  ⟨h.1, h'.2.1, h.2.2.1.trans h'.2.2.1, h.2.2.2.1.trans h'.2.2.2.1,
    h.2.2.2.2.trans h'.2.2.2.2⟩

/-- A representative may be chosen for every class. -/
theorem exists_toClass_eq (a : MarkingClass X) : ∃ M : Marking X, M.toClass = a :=
  Quotient.exists_rep a

variable [FiniteDimensional ℝ E]

/-- A homeomorphism fixing the boundary and isotopic to the identity through such preserves the
orientation. -/
theorem mem_homeoGroup_of_isotopic {h : S ≃ₜ S}
    (hh : Homeomorph.IsotopicThrough (Homeomorph.fixing (I.boundary S)) h 1) :
    h ∈ homeoGroup X.orientation (∅ : Set S) := by
  have := X.t2Space
  obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopicThrough_iff.1 hh.symm
  choose k hk hkF using hF
  have he : ∀ {f g : S ≃ₜ S}, (∀ x, f x = g x) → f = g := fun {f g} e => Homeomorph.ext e
  have hk0 : k 0 = 1 := he fun x => by rw [hkF 0 x, h0]
  have hk1 : k 1 = h := he fun x => by rw [hkF 1 x, h1]
  exact hk1 ▸ Surface.mem_homeoGroup_of_isotopy (F := k)
    (by convert F.continuous using 1; exact funext fun p => hkF p.1 p.2) hk0 hk 1

/-- The homeomorphisms of the group which are isotopic to the identity fixing the boundary. -/
def IsIsotopy (h : homeoGroup X.orientation (∅ : Set S)) : Prop :=
  Homeomorph.IsotopicThrough (Homeomorph.fixing (I.boundary S)) (h : S ≃ₜ S) 1

/-- An isotopy keeps the class of a marking. -/
theorem toClass_imageMarking {h : homeoGroup X.orientation (∅ : Set S)} (hh : IsIsotopy h)
    (M : Marking X) : (imageMarking h M).toClass = M.toClass :=
  (Quotient.sound (show Marking.Isotopic M (imageMarking h M) from
    ⟨⟨h, homeoGroup_le_fixing h.2⟩, Homeomorph.mem_isotopicToOne.2 hh,
      isImage_imageMarking h M⟩)).symm

/-- Markings of one class differ by an isotopy. -/
theorem exists_imageMarking_eq (h : M.toClass = M'.toClass) :
    ∃ g : homeoGroup X.orientation (∅ : Set S), IsIsotopy g ∧ imageMarking g M = M' := by
  obtain ⟨g, hg, hi⟩ := (Quotient.exact h : Marking.Isotopic M M')
  have hg' := Homeomorph.mem_isotopicToOne.1 hg
  exact ⟨⟨g, mem_homeoGroup_of_isotopic hg'⟩, hg', (eq_imageMarking _ hi).symm⟩

variable (h : homeoGroup X.orientation (∅ : Set S))

/-- Images of adapted sets are adapted to the image. -/
theorem isAdapted_imageMarking (hU : M.IsAdapted U) :
    (imageMarking h M).IsAdapted ((h : S ≃ₜ S) '' U) := by
  obtain ⟨D, hD, hU⟩ := hU
  exact ⟨_, image_mono hD, isCutComponent_image h hU⟩

/-- A homeomorphism keeps agreement outside a set. -/
theorem agreeOutside_imageMarking (hM : Marking.AgreeOutside U M M') :
    Marking.AgreeOutside ((h : S ≃ₜ S) '' U) (imageMarking h M) (imageMarking h M') := by
  have hinj : Function.Injective fun A : Set S => (h : S ≃ₜ S) '' A :=
    image_injective.2 (h : S ≃ₜ S).injective
  have hout : ∀ N : Marking X, {c ∈ (imageMarking h N).curves | ¬ c ⊆ (h : S ≃ₜ S) '' U} =
      (fun c => (h : S ≃ₜ S) '' c) '' {c ∈ N.curves | ¬ c ⊆ U} := by
    intro N
    ext c
    constructor
    · rintro ⟨⟨d, hd, rfl⟩, hdU⟩
      exact ⟨d, ⟨hd, fun hs => hdU (image_mono hs)⟩, rfl⟩
    · rintro ⟨d, ⟨hd, hdU⟩, rfl⟩
      exact ⟨⟨d, hd, rfl⟩, fun hs => hdU ((image_subset_image_iff (h : S ≃ₜ S).injective).1 hs)⟩
  refine ⟨isAdapted_imageMarking h hM.1, isAdapted_imageMarking h hM.2.1,
    (hout M).trans (hM.2.2.1 ▸ (hout M').symm), ?_, ?_⟩
  · show (h : S ≃ₜ S) '' M.points \ _ = (h : S ≃ₜ S) '' M'.points \ _
    rw [← image_sdiff (h : S ≃ₜ S).injective, ← image_sdiff (h : S ≃ₜ S).injective, hM.2.2.2.1]
  · show (fun A => (h : S ≃ₜ S) '' A) '' M.seams \ seamsIn _ _ =
      (fun A => (h : S ≃ₜ S) '' A) '' M'.seams \ seamsIn _ _
    simp only [imageMarking, seamsIn_image]
    rw [← image_sdiff hinj, ← image_sdiff hinj, hM.2.2.2.2]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- The type of a subset is carried along by a homeomorphism. -/
theorem isOfType_image (e : S ≃ₜ S) {g n p : ℕ} (hU : IsOfType U g n p) :
    IsOfType (e '' U) g n p := by
  obtain ⟨D, P, h1, h2, h3, h4, ⟨f⟩⟩ := hU
  exact ⟨D, P, h1, h2, h3, h4, ⟨(e.image U).symm.trans f⟩⟩

omit [FiniteDimensional ℝ E] in
/-- A homeomorphism keeps the places of moves. -/
theorem isMovePiece_image (e : S ≃ₜ S) (hU : Marking.IsMovePiece U) :
    Marking.IsMovePiece (e '' U) :=
  hU.imp (isOfType_image e) (Or.imp (isOfType_image e) (isOfType_image e))

/-- A move out of a class starts at every representative of the class. -/
theorem exists_agreeOutside_of_adj {a b : MarkingClass X} (hab : (moveGraph X).Adj a b)
    (hM : M.toClass = a) :
    ∃ (N : Marking X) (V : Set S), N.toClass = b ∧ Marking.IsMovePiece V ∧
      Marking.AgreeOutside V M N := by
  have main : ∀ M₀ M₁ : Marking X, ∀ V : Set S, M₀.toClass = a → M₁.toClass = b →
      Marking.IsMovePiece V → Marking.AgreeOutside V M₀ M₁ →
      ∃ (N : Marking X) (V : Set S), N.toClass = b ∧ Marking.IsMovePiece V ∧
        Marking.AgreeOutside V M N := by
    intro M₀ M₁ V h₀ h₁ hV hagree
    obtain ⟨g, hg, hgM⟩ := exists_imageMarking_eq (h₀.trans hM.symm)
    exact ⟨imageMarking g M₁, _, (toClass_imageMarking hg M₁).trans h₁, isMovePiece_image _ hV,
      hgM ▸ agreeOutside_imageMarking g hagree⟩
  rcases ((SimpleGraph.fromRel_adj _ _ _).1 hab).2 with
    ⟨M₀, M₁, V, h₀, h₁, hV, hagree⟩ | ⟨M₁, M₀, V, h₁, h₀, hV, hagree⟩
  exacts [main M₀ M₁ V h₀ h₁ hV hagree, main M₀ M₁ V h₀ h₁ hV (agreeOutside_symm hagree)]

/-- Two markings differ by one step: they agree outside the place of a move. -/
def IsStep (M M' : Marking X) : Prop :=
  ∃ U : Set S, Marking.IsMovePiece U ∧ Marking.AgreeOutside U M M'

end BordismPresentation.Markings
