import Canon.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.CoCartesianHomotopy
import Canon.Lemmas.InfinityCat.CoCartesianHomotopyUnique
import Canon.Lemmas.InfinityCat.CoCartesianTransportRel
import Canon.Lemmas.InfinityCat.CoreflectiveAnodyne
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.ModuleUnit.NerveSquare
import Canon.Lemmas.InfinityCat.NerveEdges
import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.InfinityCat.SectionKan.SlotTransport

/-!
# Pushforwards of a section

Let `p` be a coCartesian fibration over the nerve of a category `P`, with a section `s`.  The
pushforwards of the values of `s` along all arrows of `P` are the values of one map from the nerve
of the category of arrows, and this map is unique up to natural equivalence over the base.

## Main results

* `ComplementaryLemmas.exists_pushforwards`: existence.
* `ComplementaryLemmas.areNaturallyEquivalentOver_pushforwards`: uniqueness.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace ComplementaryLemmas

variable {P : Type u} [Category.{0} P] {X : SSet.{u}} {p : X ⟶ nerve P} {s : nerve P ⟶ X}

/-- The homotopy of the identity transformation is constant. -/
theorem nerveHomotopy_id {J D : Type u} [Category.{0} J] [Category.{0} D] (F : J ⥤ D) :
    nerveHomotopy (𝟙 F) = fst (nerve J) Δ[1] ≫ nerveMap F :=
  nerveHomotopy_eqToHom rfl

/-- **Pushforwards of a section**: a section of a coCartesian fibration extends from the identities
to all arrows, so that a morphism of arrows with invertible part on the sources goes to a
coCartesian edge. -/
theorem exists_pushforwards (hp : IsCoCartesianFibration p) (hs : s ≫ p = 𝟙 (nerve P)) :
    ∃ B : nerve (Arrow P) ⟶ X, B ≫ p = nerveMap Arrow.rightFunc ∧
      nerveMap { obj a := Arrow.mk (𝟙 a), map f := Arrow.homMk f f : P ⥤ Arrow P } ≫ B = s ∧
      ∀ {f g : Arrow P} (e : f ⟶ g), IsIso e.left →
        IsCoCartesianEdge p (B.app _ (nerve.edgeMk e).edge) := by
  let T : P ⥤ Arrow P := { obj a := Arrow.mk (𝟙 a), map f := Arrow.homMk f f }
  have hT : nerveMap T ≫ nerveMap Arrow.leftFunc = 𝟙 (nerve P) := rfl
  have : Mono (nerveMap T) := mono_of_mono_fac hT
  have hH : (nerveMap T ▷ Δ[1]) ≫ nerveHomotopy Arrow.leftToRight = fst (nerve P) Δ[1] :=
    (nerveMap_whiskerRight_nerveHomotopy T Arrow.leftToRight).trans (nerveHomotopy_id (𝟭 P))
  obtain ⟨G, hGp, hGi, hG₀, hGe⟩ := hp.exists_coCartesian_homotopy_of_mono (nerveMap T)
    (nerveMap Arrow.leftFunc ≫ s) (nerveHomotopy Arrow.leftToRight) (fst _ _ ≫ s)
    (by rw [ι₀_nerveHomotopy, Category.assoc, hs, Category.comp_id])
    (by rw [hH, Category.assoc, hs, Category.comp_id])
    (by rw [ι₀_fst_assoc, reassoc_of% hT]) fun k => by
      rw [component_fst_comp]
      exact isCoCartesianEdge_σ hp.1 _
  refine ⟨ι₁ ≫ G, ?_, ?_, fun {f g} e he => isCoCartesianEdge_app_end hp.1 G _ ?_ hGe⟩
  · rw [Category.assoc, hGp, ι₁_nerveHomotopy]
  · change nerveMap T ≫ ι₁ ≫ G = s
    rw [← ι₁_comp_assoc, hGi, ι₁_fst_assoc]
  · have := hp.1
    have : Quasicategory X := quasicategory_of_innerFibration p
    have hl : IsInvertibleEdge ((nerve.edgeMk e).map (nerveMap (Arrow.leftFunc (C := P)))) :=
      (isInvertibleEdge_iff_isIso_homEquiv _).2 (by
        rw [nerve.homEquiv_edgeMk_map_nerveMap]
        exact he)
    rw [hG₀]
    exact isCoCartesianEdge_of_isInvertibleEdge hp.1 (((nerve.edgeMk e).map _).map s)
      ((isInvertibleEdge_iff_edge _).1 (hl.map s))

/-- **Uniqueness of the pushforwards**: two such families are naturally equivalent over the base as
soon as their restrictions to the identities are. -/
theorem areNaturallyEquivalentOver_pushforwards (hp : IsCoCartesianFibration p)
    {B B' : nerve (Arrow P) ⟶ X} (hB : B ≫ p = nerveMap Arrow.rightFunc)
    (hB' : B' ≫ p = nerveMap Arrow.rightFunc)
    (hBc : ∀ {f g : Arrow P} (e : f ⟶ g), IsIso e.left →
      IsCoCartesianEdge p (B.app _ (nerve.edgeMk e).edge))
    (hBc' : ∀ {f g : Arrow P} (e : f ⟶ g), IsIso e.left →
      IsCoCartesianEdge p (B'.app _ (nerve.edgeMk e).edge))
    (h : AreNaturallyEquivalentOver p
      (nerveMap { obj a := Arrow.mk (𝟙 a), map f := Arrow.homMk f f : P ⥤ Arrow P } ≫ B)
      (nerveMap { obj a := Arrow.mk (𝟙 a), map f := Arrow.homMk f f : P ⥤ Arrow P } ≫ B')) :
    AreNaturallyEquivalentOver p B B' := by
  let T : P ⥤ Arrow P := { obj a := Arrow.mk (𝟙 a), map f := Arrow.homMk f f }
  let ε : Arrow.leftFunc ⋙ T ⟶ 𝟭 (Arrow P) :=
    { app f := Arrow.homMk (𝟙 f.left) f.hom
      naturality f g e := Arrow.hom_ext _ _
        ((Category.comp_id e.left).trans (Category.id_comp e.left).symm) (Arrow.w e) }
  have := hp.1
  have : Quasicategory X := quasicategory_of_innerFibration p
  have hε : ∀ {D : nerve (Arrow P) ⟶ X}, D ≫ p = nerveMap Arrow.rightFunc →
      (nerveHomotopy ε ≫ D) ≫ p = nerveHomotopy (Functor.whiskerRight ε Arrow.rightFunc) := by
    intro D hD
    rw [Category.assoc, hD]
    exact nerveHomotopy_whiskerRight ε Arrow.rightFunc
  have hεc : ∀ {D : nerve (Arrow P) ⟶ X}, (∀ {f g : Arrow P} (e : f ⟶ g), IsIso e.left →
      IsCoCartesianEdge p (D.app _ (nerve.edgeMk e).edge)) → ∀ k : (nerve (Arrow P)) _⦋0⦌,
        IsCoCartesianEdge p
          (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ nerveHomotopy ε ≫ D)) := by
    intro D hD k
    obtain ⟨f, rfl⟩ := nerveEquiv.symm.surjective k
    have e := component_nerveHomotopy ε f
    rw [← Category.assoc, SSet.yonedaEquiv_comp, e]
    exact hD (ε.app f) (inferInstanceAs (IsIso (𝟙 f.left)))
  have hε₀ : ∀ D : nerve (Arrow P) ⟶ X,
      ι₀ ≫ nerveHomotopy ε ≫ D = nerveMap Arrow.leftFunc ≫ nerveMap T ≫ D := fun D => by
    rw [← Category.assoc, ι₀_nerveHomotopy]
    rfl
  have hε₁ : ∀ D : nerve (Arrow P) ⟶ X, ι₁ ≫ nerveHomotopy ε ≫ D = D := fun D => by
    rw [← Category.assoc, ι₁_nerveHomotopy]
    rfl
  obtain ⟨c, c₀, c₁, cp, hc⟩ := h.exists_invertibleTransformation
  have hcp : c ≫ p = fst (nerve P) Δ[1] := by
    rw [cp, Category.assoc, hB]
    rfl
  obtain ⟨b, hbp, hb₀, hb₁, hb⟩ := exists_composite_nerveHomotopy hp.1 (α := 𝟙 Arrow.leftFunc)
    (β := Functor.whiskerRight ε Arrow.rightFunc) (a := (nerveMap Arrow.leftFunc ▷ Δ[1]) ≫ c)
    (b := nerveHomotopy ε ≫ B')
    (by rw [Category.assoc, hcp, nerveHomotopy_id, whiskerRight_fst]) (hε hB')
    (by rw [ι₁_comp_assoc, c₁, hε₀]) (fun k => by
      rw [lift_whiskerRight_assoc, SSet.const_comp]
      exact isCoCartesianEdge_of_isInvertibleEdge hp.1 _ ((isInvertibleEdge_iff_edge _).1 (hc _)))
    (hεc hBc')
  obtain ⟨d, d₀, d₁, dp, hd⟩ := hp.exists_invertible_between_ends (nerveHomotopy ε ≫ B) b
    (hbp.trans ((congrArg nerveHomotopy (Category.id_comp _)).trans (hε hB).symm))
    (by rw [hb₀, ι₀_comp_assoc, c₀, hε₀]) (hεc hBc) hb
  refine areNaturallyEquivalentOver_of_transformation d (d₀.trans (hε₁ B))
    (d₁.trans (hb₁.trans (hε₁ B'))) ?_ hd
  rw [dp, ← Category.assoc ι₁, hε₁]

end ComplementaryLemmas
