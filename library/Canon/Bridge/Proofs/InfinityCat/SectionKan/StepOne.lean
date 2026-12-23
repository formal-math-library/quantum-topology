import Canon.Bridge.Proofs.InfinityCat.SectionKan.Restrict
import Canon.Lemmas.InfinityCat.SectionKan.Extension
import Canon.Lemmas.InfinityCat.SectionKan.Steps

/-!
# Sections with coCartesian images from those on a wide subcategory

Let `p` be an inner fibration over the nerve of `B`, `W` and `I` classes of arrows of `B` and `o`
an object.  Restriction from the sections that send `I` to coCartesian edges to those on the
subcategory of `W` has a left adjoint, the relative left Kan extension, provided these diagrams
have colimit cones over `p`, the extensions send the arrows in `I` into `o` to coCartesian edges,
and these arrows detect all of `I` (Lurie, *Higher algebra*, Section 3.1.3).

## Main results

* `InfinityCat.SectionKan.exists_adjunction_restrictSub`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.SectionKan

open KanExtension

variable {B : Type u} [Category.{0} B] {W I : MorphismProperty B} [W.IsMultiplicative]
  {X : SSet.{u}} {p : X ⟶ nerve B}

/-- **Restriction to the subcategory has a left adjoint.** -/
theorem exists_adjunction_restrictSub [InnerFibration p] (o : B)
    (hcone : ∀ s : nerve (Sub W) ⟶ X, s ≫ p = nerveMap (subIncl W) →
      homVertexEquiv _ X s ∈ cartesianCondition p (nerveMap (subIncl W)) I →
      ∀ b, ¬ Stage.IsBottom (fun _ : B ↦ True) W b →
        ∃ F : nerve (Join (Below (Stage.IsBottom (fun _ : B ↦ True) W) b) (Fin 1)) ⟶ X,
          F ≫ p = nerveMap (cone (Stage.IsBottom (fun _ : B ↦ True) W)
              (ComposableArrows.mk₀ b)) ≫ nerveMap (Stage.proj (fun _ : B ↦ True) W) ∧
            NerveCone.IsColimitOver p F ∧
            nerveMap (Join.inclLeft _ _) ≫ F = nerveMap (CostructuredArrow.proj _ b) ≫ s)
    (hrho : ∀ t : nerve (Stage (fun _ : B ↦ True) W) ⟶ X,
      t ≫ p = nerveMap (Stage.proj (fun _ : B ↦ True) W) →
      homVertexEquiv _ X (nerveMap (Stage.bottom (fun _ : B ↦ True) W) ≫ t) ∈
        cartesianCondition p (nerveMap (subIncl W)) I →
      (∀ b, ¬ Stage.IsBottom (fun _ : B ↦ True) W b → NerveCone.IsColimitOver p (nerveMap
        (cone (Stage.IsBottom (fun _ : B ↦ True) W) (ComposableArrows.mk₀ b)) ≫ t)) →
      ∀ (b : B) (f : b ⟶ o), I f → IsCoCartesianEdge p
        ((nerveMap (Stage.top (fun _ : B ↦ True) W) ≫ t).app _ (ComposableArrows.mk₁ f)))
    (hdetect : ∀ t : nerve B ⟶ X, t ≫ p = 𝟙 _ →
      (∀ (b : B) (f : b ⟶ o), I f → IsCoCartesianEdge p (t.app _ (ComposableArrows.mk₁ f))) →
      homVertexEquiv _ X t ∈ cartesianCondition p (𝟙 (nerve B)) I) :
    ∃ (hA : Quasicategory (fullSections p (nerveMap (subIncl W))
        (cartesianCondition p (nerveMap (subIncl W)) I) : SSet.{u}))
      (hB : Quasicategory (fullSections p (𝟙 (nerve B))
        (cartesianCondition p (𝟙 (nerve B)) I) : SSet.{u}))
      (F : (⟨_, hA⟩ : QCat.{u}) ⟶ ⟨_, hB⟩),
      Nonempty (InfinityCat.Adjunction F (ObjectProperty.homMk (restrictSub W p I))) :=
  exists_adjunction_restrict (D := B) p (𝟭 B)
    (cartesianCondition p (nerveMap (subIncl W)) I) (cartesianCondition p (𝟙 (nerve B)) I)
    (fun _ hs _ ↦ pre_mem_cartesianCondition _ (Category.comp_id _) hs)
    (exists_isInitialOver_restrictBottom hcone fun t htp ht₀ htc ↦
      hdetect _ (by rw [Category.assoc, htp]; rfl) (hrho t htp ht₀ htc))

end InfinityCat.SectionKan
