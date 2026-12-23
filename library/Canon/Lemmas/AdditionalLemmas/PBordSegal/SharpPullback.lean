import Canon.Lemmas.CobordismProgram.SequentialWeakEquivalence
import Canon.Lemmas.HigherCat.HoPullbackFibrationFst
import Canon.Lemmas.HigherCat.HomotopyPullback
import Canon.Lemmas.Links2.SharpMap
import Canon.Published2.SharpMap

/-!
# Fibre products with sharp maps

A map of simplicial sets is sharp when base change along it keeps weak homotopy equivalences. It is
enough that, over every simplex, the fibre over a vertex includes into the part over the simplex by
a weak homotopy equivalence. The fibre product of a sharp map with any map is a homotopy fibre
product, with no condition on the simplicial sets.

## Main results

* `AdditionalLemmas.PBordSegal.isSharp_of_vertex`: the criterion.
* `AdditionalLemmas.PBordSegal.isHomotopyPullback_of_isSharp`: the fibre products.
-/

universe u

open CategoryTheory Simplicial Limits HomotopicalAlgebra HigherCat Published2.SharpMap
open scoped SSet.modelCategoryQuillen

namespace AdditionalLemmas.PBordSegal

variable {X A B P : SSet.{u}} {q : X ⟶ B}

/-- A map is sharp if the fibre over every vertex of every simplex of its target includes into the
part over the simplex by a weak homotopy equivalence. -/
theorem isSharp_of_vertex (h : ∀ ⦃n : ℕ⦄ (b : Δ[n] ⟶ B) (v : Δ[0] ⟶ Δ[n]) ⦃F T : SSet.{u}⦄
    ⦃t : T ⟶ X⦄ ⦃ρ : T ⟶ Δ[n]⦄ ⦃k : F ⟶ T⦄ ⦃r : F ⟶ Δ[0]⦄, IsPullback t ρ q b →
      IsPullback k r ρ v → IsWeakEquivalence k) : IsSharp q :=
  fun _ A w hw => isWeakEquivalence_of_isPullback h hw (IsPullback.of_hasPullback A.hom q).flip
    (isPullback_baseChange w q)

/-- Base change along a sharp map keeps weak homotopy equivalences, for any choice of the fibre
products. -/
theorem isWeakEquivalence_of_isSharp (hq : IsSharp q) {A' F T : SSet.{u}} {a : A ⟶ B} {w : A' ⟶ A}
    (hw : IsWeakEquivalence w) {t : T ⟶ X} {π : T ⟶ A} {k : F ⟶ T} {r : F ⟶ A'}
    (sq : IsPullback t π q a) (sq' : IsPullback k r π w) : IsWeakEquivalence k :=
  (isWeakEquivalence_baseChange_iff (Over.homMk w : Over.mk (w ≫ a) ⟶ Over.mk a) sq sq').1
    (hq _ hw)

/-- **A fibre product with a sharp map is a homotopy fibre product.** -/
theorem isHomotopyPullback_of_isSharp (hq : IsSharp q) {a : P ⟶ A} {b : P ⟶ X} {f : A ⟶ B}
    (sq : IsPullback a b f q) : IsHomotopyPullback a b f q := by
  obtain ⟨R, η, hR, hη⟩ := exists_functor_isWeakEquivalence_kanComplex.{u}
  have hB : SSet.KanComplex (R.obj B) := hR B
  let γ : B ⟶ R.obj B := η.app B
  have hγ : IsWeakEquivalence γ := hη B
  obtain ⟨A', α, f', hα', hα, _⟩ := CobordismProgram.exists_anodyne_fibration (f ≫ γ)
  obtain ⟨X', β, q', hβ', hβ, _⟩ := CobordismProgram.exists_anodyne_fibration (q ≫ γ)
  have hf' : IsSharp f' := isSharp_of_vertex fun _ _ _ _ _ _ _ _ _ =>
    isWeakEquivalence_vertex_of_fibration
  have hα₀ := IsWeakEquivalence.of_anodyneExtensions hα
  have hβ₀ := IsWeakEquivalence.of_anodyneExtensions hβ
  -- the base change of `f'` to `B`, into which `A` includes by a weak equivalence
  have sqU := IsPullback.of_hasPullback f' γ
  have hU : IsWeakEquivalence (pullback.fst f' γ) :=
    isWeakEquivalence_of_isSharp hf' hγ (IsPullback.of_horiz_isIso (fst := 𝟙 A') (g := 𝟙 _) ⟨by
      simp⟩) sqU
  let e : A ⟶ pullback f' γ := pullback.lift α f hα'
  have he₁ : e ≫ pullback.fst f' γ = α := pullback.lift_fst _ _ _
  have he₂ : e ≫ pullback.snd f' γ = f := pullback.lift_snd _ _ _
  have he : IsWeakEquivalence e := hU.of_comp_right (he₁ ▸ hα₀)
  -- the base change of this inclusion along `q`
  have sqV := IsPullback.of_hasPullback (pullback.snd f' γ) q
  let j : P ⟶ pullback (pullback.snd f' γ) q :=
    pullback.lift (a ≫ e) b (by rw [Category.assoc, he₂, sq.w])
  have hj₁ : j ≫ pullback.fst _ _ = a ≫ e := pullback.lift_fst _ _ _
  have hj₂ : j ≫ pullback.snd _ _ = b := pullback.lift_snd _ _ _
  have hj : IsWeakEquivalence j := isWeakEquivalence_of_isSharp hq he sqV.flip
    (IsPullback.of_right (by rw [hj₂, he₂]; exact sq.flip) hj₁ sqV.flip)
  -- the base change of the replacement of `X` along `f'`
  have sqQ := IsPullback.of_hasPullback f' q'
  have sqW : IsPullback (pullback.fst (pullback.snd f' γ) q ≫ pullback.fst f' γ)
      (pullback.snd (pullback.snd f' γ) q) f' (q ≫ γ) := sqV.paste_horiz sqU
  let l : pullback (pullback.snd f' γ) q ⟶ pullback f' q' :=
    pullback.lift (pullback.fst _ _ ≫ pullback.fst _ _) (pullback.snd _ _ ≫ β) (by
      rw [Category.assoc _ β, hβ', ← sqW.w])
  have hl₁ : l ≫ pullback.fst _ _ = pullback.fst _ _ ≫ pullback.fst _ _ := pullback.lift_fst _ _ _
  have hl₂ : l ≫ pullback.snd _ _ = pullback.snd _ _ ≫ β := pullback.lift_snd _ _ _
  have hl : IsWeakEquivalence l := isWeakEquivalence_of_isSharp hf' hβ₀ sqQ
    (IsPullback.of_right (by rw [hl₁, hβ']; exact sqW) hl₂ sqQ)
  have := CobordismProgram.kanComplex_of_fibration q'
  have := CobordismProgram.kanComplex_of_fibration f'
  refine ⟨sq.w, A', X', R.obj B, α, β, γ, f', q', ?_, inferInstance, inferInstance, hB, hα₀, hβ₀,
    hγ, hα'.symm, hβ'.symm, ?_⟩
  · rw [Category.assoc, Category.assoc, hα', hβ', reassoc_of% sq.w]
  · have h := (hj.comp hl).comp (isWeakEquivalence_hoPullback_lift_of_fibration_fst sqQ)
    rwa [hoPullback.comp_lift, hoPullback.lift_congr _
      (show (j ≫ l) ≫ pullback.fst _ _ = a ≫ α by
        rw [Category.assoc, hl₁, reassoc_of% hj₁, he₁])
      (show (j ≫ l) ≫ pullback.snd _ _ = b ≫ β by rw [Category.assoc, hl₂, reassoc_of% hj₂])] at h

end AdditionalLemmas.PBordSegal
