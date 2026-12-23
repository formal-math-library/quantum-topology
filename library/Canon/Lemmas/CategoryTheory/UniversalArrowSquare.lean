import Canon.Lemmas.CategoryTheory.LeftAdjointGenerators
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Adjunction.PartialAdjoint
import Mathlib.CategoryTheory.Yoneda

/-!
# Universal arrows in squares of functors

An arrow `η : M ⟶ G N` is universal when every arrow from `M` to a value of `G` factors through
it in one way.  Universal arrows compose, and in a square `e : G ⋙ v ≅ u ⋙ G'` an arrow
`η : M ⟶ G N` is pushed to `v η ≫ e : v M ⟶ G' (u N)`; pushing is compatible with composition of
squares and, when `G` and `G'` have left adjoints, pushes universal arrows to universal ones
exactly where the mate of the square is invertible.

## Main results

* `CategoryTheory.Functor.IsUniversalArrowTo`: universal arrows.
* `CategoryTheory.Functor.IsUniversalArrowTo.comp_iff`: composition and cancellation.
* `CategoryTheory.Functor.IsUniversalArrowTo.map_comp_square`: pasting of squares.
* `CategoryTheory.Adjunction.isIso_mate_app_iff`: the mate tests whether universality is kept.
-/

namespace CategoryTheory

open Category

variable {C D B C' D' B' : Type*} [Category* C] [Category* D] [Category* B] [Category* C']
  [Category* D'] [Category* B']

namespace Functor

/-- An arrow from `M` to a value of `G` through which all such arrows factor uniquely. -/
def IsUniversalArrowTo (G : D ⥤ C) {M : C} {N : D} (η : M ⟶ G.obj N) : Prop :=
  ∀ W, Function.Bijective fun φ : N ⟶ W => η ≫ G.map φ

namespace IsUniversalArrowTo

variable {G : D ⥤ C} {R : C ⥤ B}

/-- Every object with a universal arrow out of it gives a left adjoint. -/
theorem isRightAdjoint (h : ∀ M : C, ∃ (N : D) (η : M ⟶ G.obj N), G.IsUniversalArrowTo η) :
    G.IsRightAdjoint := by
  exact isRightAdjoint_of_leftAdjointObjIsDefined_eq_top (funext fun M => eq_top_iff.2 fun _ =>
    (G.leftAdjointObjIsDefined_iff_exists_universal M).2 (h M))

/-- After a universal arrow, an arrow is universal exactly when the composite is. -/
theorem comp_iff {X : B} {M : C} {N : D} {σ : X ⟶ R.obj M} (hσ : R.IsUniversalArrowTo σ)
    (η : M ⟶ G.obj N) :
    (G ⋙ R).IsUniversalArrowTo (σ ≫ R.map η) ↔ G.IsUniversalArrowTo η := by
  refine forall_congr' fun W => ?_
  have h : (fun φ : N ⟶ W => (σ ≫ R.map η) ≫ (G ⋙ R).map φ) =
      (fun ψ => σ ≫ R.map ψ) ∘ fun φ => η ≫ G.map φ :=
    funext fun φ => by simp
  exact h ▸ Function.Bijective.of_comp_iff' (hσ _) _

/-- Universality does not depend on a natural isomorphism of the functor. -/
theorem comp_iso_iff {G₁ G₂ : D ⥤ C} (e : G₁ ≅ G₂) {M : C} {N : D} (η : M ⟶ G₁.obj N) :
    G₂.IsUniversalArrowTo (η ≫ e.hom.app N) ↔ G₁.IsUniversalArrowTo η := by
  refine forall_congr' fun W => ?_
  have h : (fun φ : N ⟶ W => (η ≫ e.hom.app N) ≫ G₂.map φ) =
      ((Iso.refl M).homCongr (e.app W)) ∘ fun φ => η ≫ G₁.map φ :=
    funext fun φ => by simp [Iso.homCongr]
  exact h ▸ Equiv.comp_bijective _ _

/-- Pushing a composite of arrows through pasted squares gives the composite of the pushed
arrows. -/
theorem map_comp_square {G' : D' ⥤ C'} {R' : C' ⥤ B'} {v : C ⥤ C'} {u : D ⥤ D'} {w : B ⥤ B'}
    (eG : G ⋙ v ≅ u ⋙ G') (eR : R ⋙ w ≅ v ⋙ R') {X : B} {M : C} {N : D} (σ : X ⟶ R.obj M)
    (η : M ⟶ G.obj N) :
    w.map (σ ≫ R.map η) ≫ eR.hom.app (G.obj N) ≫ R'.map (eG.hom.app N) =
      (w.map σ ≫ eR.hom.app M) ≫ R'.map (v.map η ≫ eG.hom.app N) := by
  have h := eR.hom.naturality η
  dsimp at h
  simp [reassoc_of% h]

/-- Pushing is universal for a composite when it is for both factors. -/
theorem comp_square {G' : D' ⥤ C'} {R' : C' ⥤ B'} {v : C ⥤ C'} {u : D ⥤ D'} {w : B ⥤ B'}
    (eG : G ⋙ v ≅ u ⋙ G') (eR : R ⋙ w ≅ v ⋙ R') {X : B} {M : C} {N : D} {σ : X ⟶ R.obj M}
    {η : M ⟶ G.obj N} (hσ : R'.IsUniversalArrowTo (w.map σ ≫ eR.hom.app M)) :
    (G' ⋙ R').IsUniversalArrowTo
        (w.map (σ ≫ R.map η) ≫ eR.hom.app (G.obj N) ≫ R'.map (eG.hom.app N)) ↔
      G'.IsUniversalArrowTo (v.map η ≫ eG.hom.app N) := by
  rw [map_comp_square eG eR σ η]
  exact comp_iff hσ _

/-- Universality does not depend on an isomorphism of the source. -/
theorem precomp_iff {M M' : C} {N : D} (i : M' ⟶ M) [IsIso i] (η : M ⟶ G.obj N) :
    G.IsUniversalArrowTo (i ≫ η) ↔ G.IsUniversalArrowTo η := by
  refine forall_congr' fun W => ?_
  have h : (fun φ : N ⟶ W => (i ≫ η) ≫ G.map φ) =
      ((asIso i).symm.homCongr (Iso.refl (G.obj W))) ∘ fun φ => η ≫ G.map φ :=
    funext fun φ => by simp [Iso.homCongr]
  exact h ▸ Equiv.comp_bijective _ _

/-- Universality does not depend on an isomorphism of the target. -/
theorem postcomp_iff {M : C} {N N' : D} (i : N ⟶ N') [IsIso i] (η : M ⟶ G.obj N) :
    G.IsUniversalArrowTo (η ≫ G.map i) ↔ G.IsUniversalArrowTo η := by
  refine forall_congr' fun W => ?_
  have h : (fun φ : N' ⟶ W => (η ≫ G.map i) ≫ G.map φ) =
      (fun φ => η ≫ G.map φ) ∘ ((asIso i).symm.homCongr (Iso.refl W)) :=
    funext fun φ => by simp [Iso.homCongr]
  exact h ▸ Equiv.bijective_comp _ _

/-- Along equivalences of both categories universality is kept and reflected. -/
theorem map_equivalence_iff {G' : D' ⥤ C'} {K : C ⥤ C'} {U : D ⥤ D'} [K.IsEquivalence]
    [U.IsEquivalence] (e : G ⋙ K ≅ U ⋙ G') {M : C} {N : D} (η : M ⟶ G.obj N) :
    G'.IsUniversalArrowTo (K.map η ≫ e.hom.app N) ↔ G.IsUniversalArrowTo η := by
  have h : ∀ W, (fun φ => (K.map η ≫ e.hom.app N) ≫ G'.map φ) ∘
      (fun φ : N ⟶ W => U.map φ) =
      ((Iso.refl (K.obj M)).homCongr (e.app W)) ∘ K.map ∘ fun φ => η ≫ G.map φ := fun W =>
    funext fun φ => by
      have hn := e.hom.naturality φ
      dsimp at hn
      simp [Iso.homCongr, ← hn]
  have hU : ∀ W, Function.Bijective fun φ : N ⟶ W => U.map φ := fun W =>
    ⟨U.map_injective, U.map_surjective⟩
  have hK : ∀ A, Function.Bijective fun φ : M ⟶ A => K.map φ := fun A =>
    ⟨K.map_injective, K.map_surjective⟩
  have hW : ∀ W, (Function.Bijective fun φ => (K.map η ≫ e.hom.app N) ≫
      G'.map (φ : U.obj N ⟶ U.obj W)) ↔ Function.Bijective fun φ : N ⟶ W => η ≫ G.map φ := fun W =>
    (Function.Bijective.of_comp_iff _ (hU W)).symm.trans (by
      rw [h W, Equiv.comp_bijective]
      exact Function.Bijective.of_comp_iff' (hK _) _)
  refine ⟨fun hη W => (hW W).1 (hη _), fun hη W' => ?_⟩
  have hi := (hW (U.objPreimage W')).2 (hη _)
  have h' : (fun φ : U.obj N ⟶ W' => (K.map η ≫ e.hom.app N) ≫ G'.map φ) =
      (Iso.refl (K.obj M)).homCongr (G'.mapIso (U.objObjPreimageIso W')) ∘
        (fun φ => (K.map η ≫ e.hom.app N) ≫ G'.map φ) ∘
          (Iso.refl (U.obj N)).homCongr (U.objObjPreimageIso W').symm :=
    funext fun φ => by simp [Iso.homCongr, ← Functor.map_comp]
  rw [h', Equiv.comp_bijective, Equiv.bijective_comp]
  exact hi

/-- Along equivalences in a strict square universality is kept and reflected. -/
theorem map_equivalence_congr_iff {G' : D' ⥤ C'} {K : C ⥤ C'} {U : D ⥤ D'} [K.IsEquivalence]
    [U.IsEquivalence] (e : G ⋙ K = U ⋙ G') {M : C} {N : D} (η : M ⟶ G.obj N) :
    G'.IsUniversalArrowTo (K.map η ≫ eqToHom (congr_obj e N)) ↔ G.IsUniversalArrowTo η := by
  simpa using map_equivalence_iff (eqToIso e) η

/-- The arrow pushed along a strict square, written with a cast. -/
theorem map_eqToIso_iff {G' : D' ⥤ C'} {v : C ⥤ C'} {u : D ⥤ D'} (e : G ⋙ v = u ⋙ G') {M : C}
    {N : D} (η : M ⟶ G.obj N) :
    G'.IsUniversalArrowTo (v.map η ≫ (eqToIso e).hom.app N) ↔
      G'.IsUniversalArrowTo (v.map η ≫ eqToHom (congr_obj e N)) := by
  simp

/-- In a strict cube whose two connecting faces are equivalences, pushing keeps universality on
one side exactly when it does on the other. -/
theorem map_cube_iff {C₁ D₁ C₁' D₁' : Type*} [Category* C₁] [Category* D₁] [Category* C₁']
    [Category* D₁'] {G' : D' ⥤ C'} {v : C ⥤ C'} {u : D ⥤ D'} {G₁ : D₁ ⥤ C₁} {G₁' : D₁' ⥤ C₁'}
    {v₁ : C₁ ⥤ C₁'} {u₁ : D₁ ⥤ D₁'} {K : C ⥤ C₁} {U : D ⥤ D₁} {K' : C' ⥤ C₁'} {U' : D' ⥤ D₁'}
    [K'.IsEquivalence] [U'.IsEquivalence] (e : G ⋙ v = u ⋙ G') (e₁ : G₁ ⋙ v₁ = u₁ ⋙ G₁')
    (eK : G ⋙ K = U ⋙ G₁) (eK' : G' ⋙ K' = U' ⋙ G₁') (hv : v ⋙ K' = K ⋙ v₁)
    (hu : u ⋙ U' = U ⋙ u₁) {M : C} {N : D} (η : M ⟶ G.obj N) :
    G₁'.IsUniversalArrowTo (v₁.map (K.map η ≫ eqToHom (congr_obj eK N)) ≫
        eqToHom (congr_obj e₁ (U.obj N))) ↔
      G'.IsUniversalArrowTo (v.map η ≫ eqToHom (congr_obj e N)) := by
  have h : v₁.map (K.map η ≫ eqToHom (congr_obj eK N)) ≫ eqToHom (congr_obj e₁ (U.obj N)) =
      eqToHom (congr_obj hv M).symm ≫
        ((K'.map (v.map η ≫ eqToHom (congr_obj e N)) ≫ (eqToIso eK').hom.app (u.obj N)) ≫
          G₁'.map (eqToHom (congr_obj hu N))) := by
    have hn : K'.map (v.map η) = eqToHom (congr_obj hv M) ≫ v₁.map (K.map η) ≫
        eqToHom (congr_obj hv (G.obj N)).symm := congr_hom hv η
    simp [eqToHom_map, hn]
  rw [h, precomp_iff, postcomp_iff]
  exact map_equivalence_iff (eqToIso eK') _

/-- Equivalences after a square do not change whether pushing keeps universality. -/
theorem map_comp_equivalence_iff {C'' D'' : Type*} [Category* C''] [Category* D'']
    {G' : D' ⥤ C'} {v : C ⥤ C'} {u : D ⥤ D'} {G'' : D'' ⥤ C''} {K : C' ⥤ C''} {U : D' ⥤ D''}
    [K.IsEquivalence] [U.IsEquivalence] (e : G ⋙ v = u ⋙ G') (eK : G' ⋙ K = U ⋙ G'')
    {v₁ : C ⥤ C''} {u₁ : D ⥤ D''} (hv : v₁ = v ⋙ K) (hu : u₁ = u ⋙ U)
    (e₁ : G ⋙ v₁ = u₁ ⋙ G'') {M : C} {N : D} (η : M ⟶ G.obj N) :
    G''.IsUniversalArrowTo (v₁.map η ≫ eqToHom (congr_obj e₁ N)) ↔
      G'.IsUniversalArrowTo (v.map η ≫ eqToHom (congr_obj e N)) := by
  subst hv hu
  rw [← map_equivalence_congr_iff eK (v.map η ≫ eqToHom (congr_obj e N))]
  simp [eqToHom_map]

/-- Pushing commutes with isomorphisms of the sources. -/
theorem map_precomp_iff {G' : D' ⥤ C'} {v : C ⥤ C'} {u : D ⥤ D'} (e : G ⋙ v = u ⋙ G') {M M' : C}
    (i : M' ⟶ M) [IsIso i] {N : D} (η : M ⟶ G.obj N) :
    G'.IsUniversalArrowTo (v.map (i ≫ η) ≫ eqToHom (congr_obj e N)) ↔
      G'.IsUniversalArrowTo (v.map η ≫ eqToHom (congr_obj e N)) := by
  rw [v.map_comp, assoc, precomp_iff]

/-- Pushing commutes with isomorphisms of the targets. -/
theorem map_postcomp_iff {G' : D' ⥤ C'} {v : C ⥤ C'} {u : D ⥤ D'} (e : G ⋙ v = u ⋙ G') {M : C}
    {N N' : D} (i : N ⟶ N') [IsIso i] (η : M ⟶ G.obj N) :
    G'.IsUniversalArrowTo (v.map (η ≫ G.map i) ≫ eqToHom (congr_obj e N')) ↔
      G'.IsUniversalArrowTo (v.map η ≫ eqToHom (congr_obj e N)) := by
  have hn : v.map (G.map i) = eqToHom (congr_obj e N) ≫ G'.map (u.map i) ≫
      eqToHom (congr_obj e N').symm := congr_hom e i
  have h : v.map (η ≫ G.map i) ≫ eqToHom (congr_obj e N') =
      (v.map η ≫ eqToHom (congr_obj e N)) ≫ G'.map (u.map i) := by
    simp [hn]
  rw [h, postcomp_iff]

/-- Universal arrows along strictly commuting equivalences: every object has one as soon as its
image has. -/
theorem exists_of_map {G₁ : D' ⥤ C'} {K : C ⥤ C'} {U : D ⥤ D'} [K.IsEquivalence] [U.IsEquivalence]
    (eK : G ⋙ K = U ⋙ G₁) {M : C} {N₁ : D'} {η₁ : K.obj M ⟶ G₁.obj N₁}
    (h : G₁.IsUniversalArrowTo η₁) :
    ∃ (N : D) (η : M ⟶ G.obj N) (i : N₁ ≅ U.obj N), G.IsUniversalArrowTo η ∧
      K.map η ≫ eqToHom (congr_obj eK N) = η₁ ≫ G₁.map i.hom := by
  let i : N₁ ≅ U.obj (U.objPreimage N₁) := (U.objObjPreimageIso N₁).symm
  obtain ⟨η, hη⟩ := K.map_surjective (η₁ ≫ G₁.map i.hom ≫ eqToHom (congr_obj eK _).symm)
  have hK : K.map η ≫ eqToHom (congr_obj eK _) = η₁ ≫ G₁.map i.hom := by simp [hη]
  refine ⟨_, η, i, (map_equivalence_iff (eqToIso eK) η).1 ?_, hK⟩
  rw [eqToIso.hom, eqToHom_app, hK]
  exact (postcomp_iff i.hom η₁).2 h

/-- Universal arrows for two factors, each kept by a family of squares, compose to one for the
composite. -/
theorem of_comp {G₀ : D ⥤ B} (h₀ : G₀ = G ⋙ R) {X : B} {M : C} {N : D} {σ : X ⟶ R.obj M}
    (hσ : R.IsUniversalArrowTo σ) {η : M ⟶ G.obj N} (hη : G.IsUniversalArrowTo η) :
    G₀.IsUniversalArrowTo (σ ≫ R.map η ≫ eqToHom (congr_obj h₀ N).symm) := by
  subst h₀
  simpa using (comp_iff hσ η).2 hη

/-- If a square keeps one universal arrow out of an object, it keeps all. -/
theorem map_of_unique {G' : D' ⥤ C'} {v : C ⥤ C'} {u : D ⥤ D'} (e : G ⋙ v = u ⋙ G') {M : C}
    {N N' : D} {η : M ⟶ G.obj N} {η' : M ⟶ G.obj N'} (hη : G.IsUniversalArrowTo η)
    (hη' : G.IsUniversalArrowTo η')
    (h : G'.IsUniversalArrowTo (v.map η ≫ eqToHom (congr_obj e N))) :
    G'.IsUniversalArrowTo (v.map η' ≫ eqToHom (congr_obj e N')) := by
  obtain ⟨i, hi : η ≫ G.map i = η'⟩ := (hη N').2 η'
  obtain ⟨j, hj : η' ≫ G.map j = η⟩ := (hη' N).2 η
  have : IsIso i := ⟨⟨j, (hη N).1 (by simp [reassoc_of% hi, hj]),
    (hη' N').1 (by simp [reassoc_of% hj, hi])⟩⟩
  rw [← hi]
  exact (map_postcomp_iff e i η).2 h

/-- A composite of arrows kept by two squares is kept by their composite. -/
theorem map_of_comp {G' : D' ⥤ C'} {R' : C' ⥤ B'} {v : C ⥤ C'} {u : D ⥤ D'} {w : B ⥤ B'}
    {G₀ : D ⥤ B} {G₀' : D' ⥤ B'} (h₀ : G₀ = G ⋙ R) (h₀' : G₀' = G' ⋙ R') (e : G ⋙ v = u ⋙ G')
    (eR : R ⋙ w = v ⋙ R') (e₀ : G₀ ⋙ w = u ⋙ G₀') {X : B} {M : C} {N : D} {σ : X ⟶ R.obj M}
    (hσ : R'.IsUniversalArrowTo (w.map σ ≫ eqToHom (congr_obj eR M))) (η : M ⟶ G.obj N) :
    G₀'.IsUniversalArrowTo
        (w.map (σ ≫ R.map η ≫ eqToHom (congr_obj h₀ N).symm) ≫ eqToHom (congr_obj e₀ N)) ↔
      G'.IsUniversalArrowTo (v.map η ≫ eqToHom (congr_obj e N)) := by
  subst h₀ h₀'
  have := comp_square (eqToIso e) (eqToIso eR) (σ := σ) (η := η) (by simpa using hσ)
  simpa [eqToHom_map] using this

/-- Two pasted squares keep universal arrows as soon as a square with the composites does. -/
theorem map_paste {G' : D' ⥤ C'} {R' : C' ⥤ B'} {v : C ⥤ C'} {u : D ⥤ D'} {w : B ⥤ B'}
    {G₀ : D ⥤ B} {G₀' : D' ⥤ B'} (h₀ : G₀ = G ⋙ R) (h₀' : G₀' = G' ⋙ R') (e : G ⋙ v = u ⋙ G')
    (eR : R ⋙ w = v ⋙ R') (e₀ : G₀ ⋙ w = u ⋙ G₀') {X : B} {N : D}
    {ζ : X ⟶ R.obj (G.obj N)} (hζ : (G ⋙ R).IsUniversalArrowTo ζ)
    (h : ∀ η : X ⟶ G₀.obj N, G₀.IsUniversalArrowTo η →
      G₀'.IsUniversalArrowTo (w.map η ≫ eqToHom (congr_obj e₀ N))) :
    (G' ⋙ R').IsUniversalArrowTo (w.map ζ ≫ (eqToIso eR).hom.app (G.obj N) ≫
      R'.map ((eqToIso e).hom.app N)) := by
  subst h₀ h₀'
  simpa [eqToHom_map] using h ζ hζ

end IsUniversalArrowTo

end Functor

namespace Adjunction

variable {L : C ⥤ D} {G : D ⥤ C} (adj : L ⊣ G)

/-- The unit of an adjunction is universal. -/
theorem isUniversalArrowTo_unit (M : C) : G.IsUniversalArrowTo (adj.unit.app M) := fun W => by
  have h : (fun φ : L.obj M ⟶ W => adj.unit.app M ≫ G.map φ) = adj.homEquiv M W :=
    funext fun φ => (adj.homEquiv_unit _ _ φ).symm
  exact h ▸ (adj.homEquiv M W).bijective

/-- An arrow is universal exactly when its transpose is invertible. -/
theorem isUniversalArrowTo_iff {M : C} {N : D} (η : M ⟶ G.obj N) :
    G.IsUniversalArrowTo η ↔ IsIso ((adj.homEquiv M N).symm η) := by
  have h : ∀ W, (fun φ : N ⟶ W => η ≫ G.map φ) =
      adj.homEquiv M W ∘ fun φ => (adj.homEquiv M N).symm η ≫ φ := fun W => funext fun φ => by
    simp [adj.homEquiv_naturality_right]
  rw [Functor.IsUniversalArrowTo]
  simp only [h, Equiv.comp_bijective]
  exact ⟨fun hb => isIso_of_coyoneda_map_bijective _ fun W => hb W,
    fun hi W => (asIso ((adj.homEquiv M N).symm η)).homFromEquiv (Z := W) |>.symm.bijective⟩

variable {L' : C' ⥤ D'} {G' : D' ⥤ C'} (adj' : L' ⊣ G') {v : C ⥤ C'} {u : D ⥤ D'}

/-- The mate of a square is invertible at an object exactly when the square pushes universal
arrows out of it to universal arrows. -/
theorem isIso_mate_app_iff (e : G ⋙ v ≅ u ⋙ G') (M : C) :
    IsIso (((mateEquiv adj adj').symm (TwoSquare.mk _ _ _ _ e.hom)).natTrans.app M) ↔
      ∀ (N : D) (η : M ⟶ G.obj N), G.IsUniversalArrowTo η →
        G'.IsUniversalArrowTo (v.map η ≫ e.hom.app N) := by
  have key : ((mateEquiv adj adj').symm (TwoSquare.mk _ _ _ _ e.hom)).natTrans.app M =
      (adj'.homEquiv (v.obj M) (u.obj (L.obj M))).symm
        (v.map (adj.unit.app M) ≫ e.hom.app (L.obj M)) := by
    simp [mateEquiv, homEquiv_counit]
  refine (iff_of_eq (congrArg (fun f => IsIso f) key)).trans
    ((adj'.isUniversalArrowTo_iff (v.map (adj.unit.app M) ≫ e.hom.app (L.obj M))).symm.trans ?_)
  refine ⟨fun h N η hη => ?_, fun h => h _ _ (adj.isUniversalArrowTo_unit M)⟩
  have : IsIso ((adj.homEquiv M N).symm η) := (adj.isUniversalArrowTo_iff η).1 hη
  let a := (adj.homEquiv M N).symm η
  have hη' : v.map η ≫ e.hom.app N = (v.map (adj.unit.app M) ≫ e.hom.app (L.obj M)) ≫
      G'.map (u.map a) := by
    have hn := e.hom.naturality a
    dsimp at hn
    rw [Category.assoc, ← hn, ← v.map_comp_assoc,
      show adj.unit.app M ≫ G.map a = η from
        (adj.homEquiv_unit _ _ a).symm.trans (Equiv.apply_symm_apply _ _)]
  intro W
  have h' : (fun φ : u.obj N ⟶ W => (v.map η ≫ e.hom.app N) ≫ G'.map φ) =
      (fun ψ => (v.map (adj.unit.app M) ≫ e.hom.app (L.obj M)) ≫ G'.map ψ) ∘
        fun φ => u.map a ≫ φ :=
    funext fun φ => by
      simp only [Function.comp_apply, hη', Category.assoc, Functor.map_comp]
  exact h' ▸ (h W).comp ((asIso (u.map a)).homFromEquiv (Z := W) |>.symm.bijective)

end Adjunction

end CategoryTheory
