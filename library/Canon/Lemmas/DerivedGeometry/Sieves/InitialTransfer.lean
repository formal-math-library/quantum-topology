import Canon.Lemmas.DerivedGeometry.MappingPrestack.RelativeStack
import Canon.Lemmas.DerivedGeometry.Sieves.EtaleDescent
import Canon.Lemmas.InfinityCat.Corepresenting
import Canon.Lemmas.InfinityCat.IdempotentTransformation
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.InitialBaseChange
import Canon.Lemmas.InfinityCat.StronglyFinal

/-!
# Arrows initial among those they map to

An arrow out of a point is an epimorphism when it is strongly initial among the arrows receiving a
map from it.  This is unchanged along trivial fibrations and along equivalences of quasicategories
and by invertible maps of arrows.

## Main definitions and results

* `InfinityCat.LeftLocalization.IsEpiArrow`.
* `InfinityCat.LeftLocalization.IsEpiArrow.map_of_isEquivalence`,
  `InfinityCat.LeftLocalization.IsEpiArrow.of_edge`: the invariance.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite

noncomputable section

namespace InfinityCat.LeftLocalization

variable {L L' : SSet.{u}}

/-- A trivial fibration restricted to full subcomplexes of vertices and their preimages reflects
and preserves strongly initial vertices. -/
theorem isStronglyInitial_preimage_iff {φ : L ⟶ L'} (hφ : SSet.trivialFibrations φ)
    {P : Set (L _⦋0⦌)} {Q : Set (L' _⦋0⦌)} (hPQ : ∀ z, φ.app _ z ∈ Q ↔ z ∈ P) {c : L _⦋0⦌}
    (hc : c ∈ P) :
    IsStronglyInitial (X := (fullSubcomplex L' Q : SSet.{u}))
        ⟨φ.app _ c, (vertex_mem_fullSubcomplex_iff _).2 ((hPQ c).2 hc)⟩ ↔
      IsStronglyInitial (X := (fullSubcomplex L P : SSet.{u}))
        ⟨c, (vertex_mem_fullSubcomplex_iff _).2 hc⟩ := by
  have e : (fullSubcomplex L' Q).preimage φ = fullSubcomplex L P :=
    (DerivedGeometry.preimage_fullSubcomplex_eq φ (𝟙 L) (P := Q) (Q := P) hPQ).trans
      (Subfunctor.ext rfl)
  suffices ∀ (A : L.Subcomplex) (hA : (fullSubcomplex L' Q).preimage φ = A)
      (hcA : c ∈ A.obj (op ⦋0⦌)),
      (IsStronglyInitial (X := (fullSubcomplex L' Q : SSet.{u}))
          ⟨φ.app _ c, (vertex_mem_fullSubcomplex_iff _).2 ((hPQ c).2 hc)⟩ ↔
        IsStronglyInitial (X := (A : SSet.{u})) ⟨c, hcA⟩) from this _ e _
  rintro _ rfl hcA
  exact isStronglyInitial_app_iff_of_trivialFibration
    (φ := SSet.Subcomplex.fromPreimage (fullSubcomplex L' Q) φ)
    (MorphismProperty.of_isPullback (P := (MorphismProperty.monomorphisms SSet.{u}).rlp)
      (isPullback_fromPreimage φ _) hφ) ⟨c, hcA⟩

variable {S T : SSet.{u}}

/-- An arrow out of a point is an epimorphism when it is strongly initial among the arrows that
receive a map from it. -/
def IsEpiArrow {s : S _⦋0⦌} (c : (slice s) _⦋0⦌) : Prop :=
  IsStronglyInitial (X := (fullSubcomplex (slice s) {z | Nonempty (SSet.Edge c z)} : SSet.{u}))
    ⟨c, (vertex_mem_fullSubcomplex_iff _).2 ⟨SSet.Edge.id c⟩⟩

/-- An arrow is an epimorphism when it is strongly initial among arrows that form a set closed
under maps. -/
theorem IsEpiArrow.of_set [SSet.Quasicategory S] {s : S _⦋0⦌} {c : (slice s) _⦋0⦌}
    (P : Set ((slice s) _⦋0⦌)) (hP : ∀ {a b}, SSet.Edge a b → a ∈ P → b ∈ P) (hc : c ∈ P)
    (h : IsStronglyInitial (X := (fullSubcomplex (slice s) P : SSet.{u}))
      ⟨c, (vertex_mem_fullSubcomplex_iff _).2 hc⟩) : IsEpiArrow c := by
  have : P = {z | Nonempty (SSet.Edge c z)} := Set.ext fun z => ⟨fun hz => by
    obtain ⟨σ, h₀, h₁⟩ := exists_boundary_one (X := (fullSubcomplex (slice s) P : SSet.{u}))
      ⟨c, (vertex_mem_fullSubcomplex_iff _).2 hc⟩ ⟨z, (vertex_mem_fullSubcomplex_iff _).2 hz⟩
    obtain ⟨E⟩ := (boundary_one_extension_iff σ).1 (h 0 σ h₀)
    exact ⟨((E.ofEq h₀ h₁).map (fullSubcomplex (slice s) P).ι).ofEq rfl rfl⟩, fun ⟨e⟩ => hP e hc⟩
  subst this
  exact h

/-- Left fibrations reflect and preserve epimorphisms. -/
theorem isEpiArrow_sliceMap_iff {p : S ⟶ T} (hl : SSet.leftFibrations p) {s : S _⦋0⦌}
    (c : (slice s) _⦋0⦌) :
    IsEpiArrow ((sliceMap p s).app _ c) ↔ IsEpiArrow c :=
  isStronglyInitial_preimage_iff (rlp_sliceMap hl s)
    (P := {z | Nonempty (SSet.Edge c z)})
    (Q := {z | Nonempty (SSet.Edge ((sliceMap p s).app _ c) z)})
    (fun z => ⟨fun ⟨g⟩ => nonempty_edge_of_sliceMap hl g, fun ⟨g⟩ => ⟨g.map _⟩⟩) ⟨SSet.Edge.id c⟩

/-- **Equivalences carry epimorphisms to epimorphisms.** -/
theorem IsEpiArrow.map_of_isEquivalence {F : S ⟶ T} (hF : IsEquivalence F) {s : S _⦋0⦌}
    {c : (slice s) _⦋0⦌} (h : IsEpiArrow c) : IsEpiArrow ((sliceMap F s).app _ c) := by
  obtain ⟨Z, f, g, i, hf, hg, hif, hig⟩ := hF.exists_trivialFibrations
  subst hig
  rw [sliceMap_comp]
  have hl : ∀ {A B : SSet.{u}} {π : A ⟶ B}, SSet.trivialFibrations π → SSet.leftFibrations π :=
    fun hπ _ _ _ hj => by
      cases hj
      exact hπ _ (MorphismProperty.monomorphisms.infer_property _)
  refine (isEpiArrow_sliceMap_iff (hl hg) _).2 ((isEpiArrow_sliceMap_iff (hl hf) _).1 ?_)
  suffices ∀ (H : S ⟶ S), H = 𝟙 S → IsEpiArrow ((sliceMap H s).app _ c) by
    have h' := this _ hif
    rw [sliceMap_comp] at h'
    exact h'
  rintro _ rfl
  rw [sliceMap_id]
  exact h

/-- Arrows joined by an invertible map are epimorphisms together. -/
theorem IsEpiArrow.of_edge [SSet.Quasicategory S] {s : S _⦋0⦌} {c d : (slice s) _⦋0⦌}
    (ε : SSet.Edge c d) (hε : IsInvertibleEdge ε) (h : IsEpiArrow c) : IsEpiArrow d := by
  have hd : d ∈ {z | Nonempty (SSet.Edge c z)} := ⟨ε⟩
  let P : Set ((slice s) _⦋0⦌) := {z | Nonempty (SSet.Edge c z)}
  have := quasicategory_slice s
  have := (leftFibrations_fullSubcomplex_ι P
    fun e ⟨e'⟩ => nonempty_edge_trans e' e).innerFibration
  have : SSet.Quasicategory (fullSubcomplex (slice s) P : SSet.{u}) :=
    SSet.quasicategory_of_innerFibration (fullSubcomplex (slice s) P).ι
  let εP : (fullSubcomplex (slice s) P : SSet.{u}) _⦋1⦌ := ⟨ε.edge, fun w => by
    obtain ⟨i, rfl⟩ : ∃ i : Fin 2, w = SimplexCategory.const ⦋0⦌ ⦋1⦌ i :=
      ⟨_, SimplexCategory.eq_const_of_zero w⟩
    fin_cases i
    · refine (congrArg (· ∈ P) ?_).mpr ⟨SSet.Edge.id c⟩
      exact (congrArg (fun φ => (slice s).map φ ε.edge) (congrArg Quiver.Hom.op
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => by fin_cases j; rfl))))).trans
          ε.src_eq
    · refine (congrArg (· ∈ P) ?_).mpr hd
      exact (congrArg (fun φ => (slice s).map φ ε.edge) (congrArg Quiver.Hom.op
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => by fin_cases j; rfl))))).trans
          ε.tgt_eq⟩
  obtain ⟨J⟩ := (isInvertibleEdge_fullSubcomplex εP
    (isInvertibleEdge_of_edge_eq (f := ε) rfl hε)).nonempty_invStruct
  have hy : IsStronglyInitial (X := (fullSubcomplex (slice s) P : SSet.{u}))
      ⟨d, (vertex_mem_fullSubcomplex_iff _).2 hd⟩ :=
    IsStronglyInitial.of_invStruct h (J.ofEq (hom' := (SSet.Edge.mk εP
      (Subtype.ext ε.src_eq) (Subtype.ext ε.tgt_eq) :
        SSet.Edge (X := (fullSubcomplex (slice s) P : SSet.{u}))
          ⟨c, (vertex_mem_fullSubcomplex_iff _).2 ⟨SSet.Edge.id c⟩⟩
          ⟨d, (vertex_mem_fullSubcomplex_iff _).2 hd⟩)) rfl)
  exact IsEpiArrow.of_set P (fun e ⟨e'⟩ => nonempty_edge_trans e' e) hd hy

end InfinityCat.LeftLocalization

end
