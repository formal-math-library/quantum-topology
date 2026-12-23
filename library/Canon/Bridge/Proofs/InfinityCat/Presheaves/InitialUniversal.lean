import Canon.Bridge.Proofs.InfinityCat.Presheaves.PointSlice
import Canon.InfinityCat.FullyFaithful
import Canon.Lemmas.InfinityCat.ColimitHigher
import Canon.Lemmas.InfinityCat.ComparisonMap
import Canon.Lemmas.InfinityCat.Filtered.LeftKan
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence

/-!
# Initial elements are universal arrows; universal arrows and fully faithfulness

Let `G : D ⟶ S` be a functor and `X` the base change along `G` of the slice of `S` under an object
`s`, so that a vertex of `X` is an object `d` with an arrow `η : s ⟶ G d`.  If the vertex is
initial in `X` then `η` is a universal arrow: arrows of `X` out of the vertex project by trivial
fibrations to `Map(d, y)` and to `Map(s, G y)`.

If an arrow is universal for `j ≫ K` at `a` and for `K` at `j a`, then `j` is an equivalence on
the mapping spaces out of `a`.  With `K` an evaluation this is the full faithfulness of the
Yoneda embedding.

See more: Lurie, *Higher topos theory*, Proposition 4.4.4.5 and Proposition 5.1.3.1.

## Main results

* `InfinityCat.exists_projections`
* `InfinityCat.isUniversalArrow_of_isStronglyInitial`
* `InfinityCat.IsUniversalArrow.isHomotopyEquivalence_mapSpaceMap`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd)

universe u

noncomputable section

namespace InfinityCat

open MapSpace

/-- The family of a map into a mapping space is that of the arrows it gives. -/
theorem MapSpace.family_eq_arrowsFamily {C M : SSet.{u}} {a b : C _⦋0⦌}
    (φ : M ⟶ SSet.mapSpace C a b) : family φ = arrowsFamily (φ ≫ toArrows) := by
  rw [MapSpace.family_eq, arrowsFamily, MonoidalClosed.uncurry_eq]
  simp only [← Category.assoc]
  congr 1

/-- A map into a mapping space is determined by its family. -/
theorem MapSpace.family_injective {C M : SSet.{u}} {a b : C _⦋0⦌}
    {φ ψ : M ⟶ SSet.mapSpace C a b} (h : family φ = family ψ) : φ = ψ := by
  refine Limits.pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  refine MonoidalClosed.uncurry_injective ?_
  ext m p
  exact congrArg (fun f => f.app m (p.2, p.1)) h

variable {X D S : SSet.{u}}

/-- A comparison map sends the class of a family of arrows to its composite with the edge. -/
theorem IsComparisonMap.cls_comp [SSet.Quasicategory S] {G : D ⟶ S} {s : S _⦋0⦌} {d y : D _⦋0⦌}
    {η : SSet.Edge s (G.app _ d)} {φ : SSet.mapSpace D d y ⟶ SSet.mapSpace S s (G.app _ y)}
    (h : IsComparisonMap G η y φ) {M : SSet.{u}} (ψ : M ⟶ SSet.mapSpace D d y) :
    edgeCls η M ≫ imageCls G ψ = MapSpace.cls (ψ ≫ φ) := by
  obtain ⟨σ, h₂, h₀, h₁⟩ := h
  refine (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).2 ⟨(ψ ▷ _) ≫ σ, ?_, ?_, ?_⟩
  · rw [whisker_exchange_assoc, h₂, CartesianMonoidalCategory.whiskerRight_snd_assoc]
  · rw [whisker_exchange_assoc, h₀]
    simp only [family, Category.assoc]
  · rw [whisker_exchange_assoc, h₁]
    simp only [family, comp_whiskerRight, Category.assoc]

variable [SSet.Quasicategory D] [SSet.Quasicategory S]

/-- Arrows out of `x` with end over `y` project by a trivial fibration to `Map(d, y)`, and to
`Map(s, G y)` by a map that differs from it by the comparison maps of the arrow of `x`. -/
theorem exists_projections {q : X ⟶ D} {G : D ⟶ S} {s : S _⦋0⦌}
    {t : X ⟶ altSlice (SSet.const s : Δ[0] ⟶ S)} (sq : IsPullback t q (altSlice.forget _) G)
    {x : X _⦋0⦌} {η : SSet.Edge s (G.app _ (q.app _ x))}
    (hη : η.edge = SSet.yonedaEquiv
      (CartesianMonoidalCategory.lift (SSet.const x) (𝟙 Δ[1]) ≫ altSlice.family t))
    (y : D _⦋0⦌) :
    ∃ ψ : pullback (altSlice.forget (SSet.const x : Δ[0] ⟶ X) ≫ q) (SSet.const y : Δ[0] ⟶ D) ⟶
        SSet.mapSpace D (q.app _ x) y,
      (MorphismProperty.monomorphisms SSet.{u}).rlp ψ ∧
      ∃ χ : pullback (altSlice.forget (SSet.const x : Δ[0] ⟶ X) ≫ q) (SSet.const y : Δ[0] ⟶ D) ⟶
          SSet.mapSpace S s (G.app _ y),
        family χ = altSlice.family (pullback.fst _ _ ≫ altSlice.forget _ ≫ t) ∧
        ∀ φ, IsComparisonMap G η y φ → MapSpace.cls (ψ ≫ φ) = MapSpace.cls χ := by
  have hq : SSet.leftFibrations q :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) sq
      (altSlice.leftFibrations_forget _)
  have := hq.innerFibration
  have : SSet.Quasicategory X := SSet.quasicategory_of_innerFibration q
  let w : altSlice (SSet.const x : Δ[0] ⟶ X) ⟶ X := altSlice.forget _
  let M : SSet.{u} := pullback (w ≫ q) (SSet.const y : Δ[0] ⟶ D)
  let i : M ⟶ altSlice (SSet.const x : Δ[0] ⟶ X) := pullback.fst _ _
  have hi : i ≫ w ≫ q = SSet.const y := pullback.condition.trans (SSet.comp_const _ _)
  -- the two projections
  obtain ⟨ψ, hψ⟩ := exists_family_eq (a := q.app _ x) (b := y) (altSlice.family i ≫ q)
    (by rw [← Category.assoc, altSlice.ι₀_family, SSet.const_comp])
    (by rw [← Category.assoc, altSlice.ι₁_family, Category.assoc]; exact hi)
  have hiy : i ≫ w ≫ t ≫ altSlice.forget _ = SSet.const (G.app _ y) := by
    rw [sq.w, reassoc_of% hi, SSet.const_comp]
  obtain ⟨χ, hχ⟩ := exists_family_eq (a := s) (b := G.app _ y)
    (altSlice.family (i ≫ w ≫ t))
    (altSlice.ι₀_family _)
    (by rw [altSlice.ι₁_family]; simpa only [Category.assoc] using hiy)
  refine ⟨ψ, ?_, χ, hχ, fun φ hφ ↦ ?_⟩
  rotate_left
  -- the square of the two ways around
  · refine (hφ.cls_comp ψ).symm.trans ?_
    let Φ : (M ⊗ Δ[1]) ⊗ Δ[1] ⟶ S := altSlice.family i ▷ Δ[1] ≫ altSlice.family t
    let a : M ⊗ Δ[1] ⟶ S := fst M Δ[1] ≫ SSet.const s
    have a₀ : SSet.ι₀ ≫ a = SSet.const s := by
      simp only [a]; rw [SSet.ι₀_fst_assoc]
    have a₁ : SSet.ι₁ ≫ a = SSet.const s := by
      simp only [a]; rw [SSet.ι₁_fst_assoc]
    have sq' := MapEdge.cls_square Φ a (family χ) (snd M Δ[1] ≫ SSet.yonedaEquiv.symm η.edge)
      (family ψ ≫ G) a₀ a₁ (ι₀_family χ) (ι₁_family χ) (ι₀_snd_edge η M) (ι₁_snd_edge η M)
      (by rw [← Category.assoc, ι₀_family, SSet.const_comp])
      (by rw [← Category.assoc, ι₁_family, SSet.const_comp])
      (by
        simp only [Φ, a]
        rw [SSet.ι₀_comp_assoc, altSlice.ι₀_family, SSet.comp_const, SSet.comp_const])
      (by
        simp only [Φ]
        rw [← comp_whiskerRight_assoc, altSlice.ι₁_family, hχ,
          ← altSlice.family_comp, Category.assoc])
      (by
        simp only [Φ]
        rw [← comp_whiskerRight_assoc, altSlice.ι₀_family, hη, Equiv.symm_apply_apply,
          ← Category.assoc (snd M Δ[1])]
        congr 1)
      (by
        simp only [Φ]
        rw [SSet.ι₁_comp_assoc, altSlice.ι₁_family, sq.w, reassoc_of% hψ])
    rw [MapEdge.cls_fst, Category.id_comp] at sq'
    exact sq'.symm
  -- the first projection is a trivial fibration
  · intro A B j hj
    have : Mono j := hj
    refine ⟨fun {a b} cs ↦ ?_⟩
    obtain ⟨c, hca, hcq⟩ := altSlice.exists_lift_family hq j (a ≫ i) (family b)
      (ι₀_family b) (by
        rw [altSlice.family_comp, Category.assoc, ← hψ, ← family_comp, cs.w, family_comp])
    have hcy : c ≫ w ≫ q = SSet.const y := by
      rw [← altSlice.ι₁_family_assoc, hcq, ι₁_family]
    refine ⟨⟨⟨pullback.lift c (SSet.stdSimplex.isTerminalObj₀.from _)
      (hcy.trans (SSet.comp_const _ _).symm), pullback.hom_ext ?_ ?_, family_injective ?_⟩⟩⟩
    · rw [Category.assoc, pullback.lift_fst, hca]
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    · rw [family_comp, hψ, ← Category.assoc, ← altSlice.family_comp]
      simp only [i]
      rw [pullback.lift_fst, hcq]

/-- An initial vertex of the base change along `G` of the slice under `s` is a universal arrow
to `G`. -/
theorem isUniversalArrow_of_isStronglyInitial {q : X ⟶ D} {G : D ⟶ S} {s : S _⦋0⦌}
    {t : X ⟶ altSlice (SSet.const s : Δ[0] ⟶ S)} (sq : IsPullback t q (altSlice.forget _) G)
    {x : X _⦋0⦌} (hx : IsStronglyInitial x) {η : SSet.Edge s (G.app _ (q.app _ x))}
    (hη : η.edge = SSet.yonedaEquiv
      (CartesianMonoidalCategory.lift (SSet.const x) (𝟙 Δ[1]) ≫ altSlice.family t)) :
    IsUniversalArrow G η := by
  have hq : SSet.leftFibrations q :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) sq
      (altSlice.leftFibrations_forget _)
  have := hq.innerFibration
  have : SSet.Quasicategory X := SSet.quasicategory_of_innerFibration q
  intro y
  obtain ⟨φ, hφ⟩ := exists_isComparisonMap η y
  refine ⟨φ, hφ, ?_⟩
  let w : altSlice (SSet.const x : Δ[0] ⟶ X) ⟶ X := altSlice.forget _
  have hw : SSet.trivialFibrations w := HomInitial.trivialFibrations_forget hx.isHomInitial
  let M : SSet.{u} := pullback (w ≫ q) (SSet.const y : Δ[0] ⟶ D)
  let i : M ⟶ altSlice (SSet.const x : Δ[0] ⟶ X) := pullback.fst _ _
  have hi : i ≫ w ≫ q = SSet.const y := pullback.condition.trans (SSet.comp_const _ _)
  obtain ⟨ψ, hψ', χ, hχ, hkey⟩ := exists_projections sq hη y
  have key := hkey φ hφ
  -- the second one as well
  obtain ⟨r, hr⟩ := altSlice.exists_family_eq (mapSpaceEval S s (G.app _ y)) MapSpace.ι₀_eval
  have hrG : r ≫ altSlice.forget _ = SSet.const y ≫ G := by
    rw [← altSlice.ι₁_family, hr, MapSpace.ι₁_eval, SSet.const_comp]
  let ρ : SSet.mapSpace S s (G.app _ y) ⟶ X := sq.lift r (SSet.const y) hrG
  have hρt : ρ ≫ t = r := sq.lift_fst _ _ _
  have hρq : ρ ≫ q = SSet.const y := sq.lift_snd _ _ _
  have hfam {A : SSet.{u}} (b : A ⟶ SSet.mapSpace S s (G.app _ y)) :
      altSlice.family (b ≫ r) = family b := by
    rw [altSlice.family_comp, hr]; rfl
  have hP : IsPullback i χ w ρ := by
    have comm : CommSq i χ w ρ := ⟨sq.hom_ext
      (altSlice.family_injective (by
        rw [Category.assoc, Category.assoc, hρt, hfam, hχ]))
      (by rw [Category.assoc, Category.assoc, hρq, SSet.comp_const, hi])⟩
    refine IsPullback.of_isLimit' comm (PullbackCone.IsLimit.mk _
      (fun c ↦ pullback.lift c.fst (SSet.stdSimplex.isTerminalObj₀.from _)
        (by rw [reassoc_of% c.condition, hρq, SSet.comp_const, SSet.comp_const]))
      (fun _ ↦ pullback.lift_fst _ _ _) (fun c ↦ family_injective ?_) ?_)
    · rw [family_comp, hχ, ← altSlice.family_comp, pullback.lift_fst_assoc,
        reassoc_of% c.condition, hρt, hfam]
    · intro c m hm _
      exact pullback.hom_ext (hm.trans (pullback.lift_fst _ _ _).symm)
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hχ' : (MorphismProperty.monomorphisms SSet.{u}).rlp χ :=
    MorphismProperty.of_isPullback hP hw
  -- conclusion
  obtain ⟨sψ, -, hsψ, -⟩ := exists_section_homotopy_over ψ fun n ↦
    hψ' _ (MorphismProperty.monomorphisms.infer_property _)
  obtain ⟨sχ, H, hsχ, H₀, H₁, -⟩ := exists_section_homotopy_over χ fun n ↦
    hχ' _ (MorphismProperty.monomorphisms.infer_property _)
  have hφ' : MapSpace.cls φ = MapSpace.cls (sψ ≫ χ) := by
    rw [← comp_cls_eq key sψ, reassoc_of% hsψ]
  refine (isHomotopyEquivalence_iff φ).2 ⟨sχ ≫ ψ, ?_, ?_⟩
  · rw [cls_comp_eq hφ']
    refine ((nonempty_homotopy_iff _ _).1 ⟨{
      h := (sψ ▷ Δ[1]) ≫ H ≫ ψ
      h₀ := by rw [SSet.ι₀_comp_assoc, reassoc_of% H₀]; rfl
      h₁ := by rw [SSet.ι₁_comp_assoc, reassoc_of% H₁, Category.assoc]; rfl
      rel := by ext _ ⟨⟨_, h⟩, _⟩; simp at h }⟩).symm.trans ?_
    rw [hsψ]
  · rw [Category.assoc, comp_cls_eq key sχ, hsχ]

omit [SSet.Quasicategory D] [SSet.Quasicategory S] in
/-- If a map of mapping spaces has a homotopy equivalence as composite with a homotopy
equivalence, it is one. -/
theorem MapSpace.isHomotopyEquivalence_of_comp {A B C : SSet.{u}} [SSet.Quasicategory A]
    [SSet.Quasicategory B] [SSet.Quasicategory C] {a a' : A _⦋0⦌} {b b' : B _⦋0⦌}
    {c c' : C _⦋0⦌} (f : SSet.mapSpace A a a' ⟶ SSet.mapSpace B b b')
    (k : SSet.mapSpace B b b' ⟶ SSet.mapSpace C c c')
    (hk : InfinityFoundations.IsHomotopyEquivalence k)
    (hfk : InfinityFoundations.IsHomotopyEquivalence (f ≫ k)) :
    InfinityFoundations.IsHomotopyEquivalence f := by
  obtain ⟨g, hg, hg'⟩ := (isHomotopyEquivalence_iff _).1 hfk
  obtain ⟨g', hg₁, -⟩ := (isHomotopyEquivalence_iff _).1 hk
  refine (isHomotopyEquivalence_iff _).2 ⟨k ≫ g, ?_, ?_⟩
  · simpa only [Category.assoc] using hg
  · have e₁ : MapSpace.cls (k ≫ g ≫ f ≫ k ≫ g') = MapSpace.cls (k ≫ g') := by
      simpa only [Category.assoc, Category.comp_id] using cls_comp_eq (comp_cls_eq hg' k) g'
    have e₂ : MapSpace.cls (k ≫ g ≫ f ≫ k ≫ g') = MapSpace.cls (k ≫ g ≫ f) := by
      simpa only [Category.assoc, Category.comp_id] using comp_cls_eq hg₁ (k ≫ g ≫ f)
    simpa only [Category.assoc] using e₂.symm.trans (e₁.trans hg₁)

/-- The tautological family of arrows is carried by `mapSpaceMap` to its image. -/
theorem whiskerRight_mapSpaceMap_eval {A B : SSet.{u}} (F : A ⟶ B) (a b : A _⦋0⦌) :
    mapSpaceMap F a b ▷ Δ[1] ≫ mapSpaceEval B (F.app _ a) (F.app _ b) =
      mapSpaceEval A a b ≫ F := by
  have h : mapSpaceMap F a b ≫ toArrows = toArrows ≫ (ihom Δ[1]).map F :=
    Limits.pullback.lift_fst _ _ _
  refine (family_eq_arrowsFamily _).trans ?_
  rw [h, ← arrowsFamily_comp, ← family_id (C := A), family_eq_arrowsFamily, Category.id_comp]

/-- If an arrow is universal for `j ≫ K` at `a` and for `K` at `j a`, then `j` is an equivalence
on the mapping spaces out of `a`. -/
theorem IsUniversalArrow.isHomotopyEquivalence_mapSpaceMap {A : SSet.{u}} [SSet.Quasicategory A]
    {j : A ⟶ D} {K : D ⟶ S} {s : S _⦋0⦌} {a : A _⦋0⦌}
    {η : SSet.Edge s (K.app _ (j.app _ a))} {η' : SSet.Edge s ((j ≫ K).app _ a)}
    (hηη : η'.edge = η.edge) (h : IsUniversalArrow K η) (h' : IsUniversalArrow (j ≫ K) η')
    (y : A _⦋0⦌) : InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap j a y) := by
  obtain ⟨φ, hφ, hφe⟩ := h (j.app _ y)
  obtain rfl : η' = η := SSet.Edge.ext hηη
  have hcomp : IsComparisonMap (j ≫ K) η' y (mapSpaceMap j a y ≫ φ) := by
    obtain ⟨σ, h₂, h₀, h₁⟩ := hφ
    refine ⟨(mapSpaceMap j a y ▷ _) ≫ σ, ?_, ?_, ?_⟩
    · rw [whisker_exchange_assoc, h₂, CartesianMonoidalCategory.whiskerRight_snd_assoc]
      rfl
    · rw [whisker_exchange_assoc, h₀]
      exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ K)
        (whiskerRight_mapSpaceMap_eval j a y))).trans (Category.assoc _ _ _)
    · rw [whisker_exchange_assoc, h₁]
      exact (comp_whiskerRight_assoc _ _ _ _).symm
  exact MapSpace.isHomotopyEquivalence_of_comp (mapSpaceMap j a y) φ hφe
    (h'.isHomotopyEquivalence hcomp)

end InfinityCat
