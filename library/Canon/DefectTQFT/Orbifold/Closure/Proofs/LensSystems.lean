/-
Systems on complements of lenses from the numbers at their leaves.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.FromLenses
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LensSystem
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.LayerData

/-!
# The systems of the lenses

With one collar for every genus, every book with lenses has a timed homeomorphism for all
straightenings, and then the complement of the leaves has a glued system with the triangulations
of the collars as free faces.  So complements of lenses have systems of the right numbers as soon
as those numbers are right.

## Main definitions

* `FieldTheoryResults.Orbifold.HasLeafNumbers`: the systems of lenses have the right numbers.

## Main results

* `FieldTheoryResults.Orbifold.hasLensSystems_of_numbers`: the systems from their numbers.
* `FieldTheoryResults.Orbifold.hasPartners_of_numbers`: partners from the numbers.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR DefectTQFT DefectTQFT.TetraSystem TensorCat
open Set Function Filter Topology
open DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (bookSchedule bookLayering bookFlips)
open FurtherProofs.Orbifold (boundarySystem continuous_bookMonodromy)
open ReshetikhinTuraev (Component anomalyFactor)
open scoped Manifold ContDiff
open SkeinStructure.GraphBasis (Model.toSpace)

noncomputable section

universe v u u'

namespace FieldTheoryResults.Orbifold

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {r : k}
  {D : SpecialOrbifoldDatum k θ} {Z : RTTheory k θ r} {V : StateValues D Z}
  {C' : Type u'} [Category.{v} C'] [MonoidalCategory C'] [BraidedCategory C']
  [RigidCategory C'] [Preadditive C'] [Linear k C'] [MonoidalPreadditive C'] [MonoidalLinear k C']
  [Fintype (TensorCat.SimpleClass C')]
  {δ : ∀ g, RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)} {K₀ : ℕ → ℝ × ℝ × ℝ → ℂ}
  {h₀ : ∀ g, 1 + g ≤ g + 2} {hδ : ∀ g, IsRegionPattern g (δ g)}
  {hK₀ : ∀ g, IsRegionChart (h₀ g) (δ g) (K₀ g)}

open scoped Classical in
/-- **The systems of lenses have the right numbers.**  Every book with lenses has
straightenings such that, for the books timed for them and every attachment of the collars `A` to
the pushed book, with the exponents `v` on them, the factor of the system times the number of the
closed bordism with the figures of the leaves and of the system is the surgery sum of the second
category with the operators `F`. -/
def HasLeafNumbers (hV : IsStateSum D Z V) (θ' : 𝟭 C' ≅ 𝟭 C') (r' : k)
    (A : ∀ g, RegionCollar (hδ g) (hK₀ g))
    (v : ∀ g, Fin (A g).system.card → Fin 4 → Fin 4 → ℕ)
    (F : ∀ g, CobordismGraph (S := DecoratedSurface.empty)
      (S' := D.dualSurface (atomSurface g) (A g).triangulation) (memberFilling g).toBordismB →
        ∀ x : Fin g → TensorCat.SimpleClass C',
          slotsObj (fun j => ((x j).outᘁ : C')) ⟶ slotsObj fun j => ((x j).outᘁ : C')) : Prop :=
  ∀ {I : Type v} (π : I → ℕ) (l : FreeMagma (Option I))
  (G : ∀ i : ListLeaf l, CobordismGraph (S := DecoratedSurface.empty)
    (S' := D.dualSurface (atomSurface (π i.label)) (A (π i.label)).triangulation)
    (memberFilling (π i.label)).toBordismB)
  (X : ExtendedBordismB BordismB.ExtendedSurface.empty BordismB.ExtendedSurface.empty)
  [ConnectedSpace X.toBordismB.carrier] (n : ℕ) (w : List (Fin (n - 1) × Bool))
  {ν : FundamentalGroup.Concat PUnit.{1} PUnit.unit ≃* PUnit.{1}}
  (P : Presentation ν w (fun _ => PUnit.unit) (fun _ => PUnit.unit)
    X.toBordismB.orientation (ContinuousMap.const X.toBordismB.carrier PUnit.unit))
  (a : ListLeaf l → ℕ) (s : ℕ), 2 ≤ n → s < n →
  (∀ i, s < a i ∧ a i + max (π i.label) 1 < n) →
  (∀ i i', i ≠ i' → a i + max (π i.label) 1 + 1 < a i' ∨
    a i' + max (π i'.label) 1 + 1 < a i) →
  InjOn (fun j : Fin n => Component.mk w j)
    {j | (j : ℕ) = s ∨ ∃ i, (j : ℕ) ∈ Icc (a i - 1) (a i + max (π i.label) 1)} →
  ∀ (hL : IsRegionLayout w (fun i : ListLeaf l => π i.label) a)
  (K : ListLeaf l → ℝ × ℝ × ℝ → ℂ) (b c h κ : ℝ) (χ : ℝ → ℝ)
  (ρ : C(SurgeryHQFT.OpenBook.page n, ℝ))
  (Φ : ∀ i : ListLeaf l, C(closedRounded (π i.label), X.toBordismB.carrier)),
  0 < c → c ≤ b → (bookFlips w).length * c + DefectTQFT.MoveBall.rate ≤ 1 / 2 →
  ContDiff ℝ ∞ χ → (∀ s, s ≤ c / 2 → χ s = 1) → (∀ s, c ≤ s → χ s = 0) →
  IsLensFamily P hL (fun i => δ (π i.label)) K b κ ρ Φ →
  ∀ (H : IsLensProfile ρ χ h), κ * Real.sqrt Canon.HandlebodyProfile.edge < h →
  (∀ i : ListLeaf l, ∃ W, IsRegionMotion (h₀ := h₀ (π i.label)) (hL.le i) (δ (π i.label))
    (K₀ (π i.label)) W ∧ K i = fun p => W 1 (K₀ (π i.label) p, p.2.2)) →
  ∀ (W' : ExtendedBordismB (listSurface (fun i => atomSurface (π i)) l)
      BordismB.ExtendedSurface.empty) (j : C(W'.toBordismB.carrier, X.toBordismB.carrier)),
  IsLensComplement Φ W'.toBordismB (ListLeaf.surfaceMap (fun i => atomSurface (π i)) l) j →
  ∀ j₁ : (listFilling (fun i => memberFilling (π i)) l).toBordismB.carrier →
    X.toBordismB.carrier,
  (listFilling (fun i => memberFilling (π i)) l).IsGluing W' X j₁ j →
  (∀ (i : ListLeaf l) (x : (SkeinStructure.GraphBasis.Model.bordism (π i.label)).carrier)
      (hx : Model.toSpace (π i.label) x ∈ closedRounded (π i.label)),
    j₁ (ListLeaf.map (fun i => memberFilling (π i)) l i x) = Φ i ⟨_, hx⟩) →
  ∀ ec : Fin P.m ≃ Component w,
  (∀ i, (Braid.strandPerm w).SameCycle (P.base (ec.symm (Component.mk w i))) i) →
  ∃ (sh : Cell.BookShears w) (slack : ℝ) (Ch : Cell.BookChoices sh slack),
  ∀ (Cs : Fin (bookLayering w).flips → Set (SurgeryHQFT.OpenBook.page n))
  (hts : ℕ → SurgeryHQFT.OpenBook.page n → ℝ)
  (hh : IsHeights (fun k => (bookLayering w).quad k '' innerSquare) Cs hts)
  (η : X.toBordismB.carrier ≃ₜ X.toBordismB.carrier)
  (τ' : Fin (bookFlips w).length × Fin 4 → ℝ × ℝ × ℝ → ℝ)
  (rad : Fin (bookFlips w).length × Fin 4 → ℝ),
  (heightLayering hh).IsTimed P.isBookMap_bookMap Ch.straighten η τ' rad →
  (∀ x, rad x < Ch.depth x.1) →
  ∀ (ℓ : Fin (bookFlips w).length →
      C(stdSimplex ℝ (Fin 4), range (lensMap H P.bookMap (continuous_bookMonodromy w))))
  (_ : IsLensLift (L := heightLayering hh) P.isBookMap_bookMap η ℓ)
  (lev : ListLeaf l → ℝ → ℝ)
  (hlev : ∀ i : ListLeaf l,
    IsBandLevel (π i.label) (DefectTQFT.MoveBall.rate / (bookFlips w).length / κ) (lev i))
  (col : C(range (lensMap H P.bookMap (continuous_bookMonodromy w)), X.toBordismB.carrier))
  (f : C(range (lensMap H P.bookMap (continuous_bookMonodromy w)), W'.toBordismB.carrier))
  (β : ∀ i : ListLeaf l, C((BordismB.cylinder (atomSurface (π i.label)).surface).carrier,
    W'.toBordismB.carrier))
  (att : {x // cutMate (((heightLayering hh).system P.isBookMap_bookMap).map η (image_empty η))
      ℓ x = none} ≃
    Σ i : ListLeaf l, Fin (doublePattern (hδ (π i.label)) (hK₀ (π i.label))).card)
  (hJ : IsAttached col (((heightLayering hh).system P.isBookMap_bookMap).map η (image_empty η))
    ℓ (fun i : ListLeaf l => doublePattern (hδ (π i.label)) (hK₀ (π i.label)))
    (fun i : ListLeaf l => (A (π i.label)).system) (fun i => (A (π i.label)).top) f β att)
  (hbd : (⋃ i, β i '' {z | cylinderHeight (atomSurface (π i.label)).surface z = 0}) =
    (𝓡∂ (2 + 1)).boundary W'.toBordismB.carrier),
  (∀ x, col ⟨_, mem_range_self x⟩ = P.bookMap x) → (∀ x, j (f x) = x) →
  (∀ i z, j (β i z) = Φ i (bandMap (hlev i) z)) →
  (boundarySystem hJ hbd).IsRegular →
  (systemFactor D (boundarySystem hJ hbd) =
    systemFactor D (((heightLayering hh).system P.isBookMap_bookMap).map η (image_empty η)) *
    ∏ i : ListLeaf l, ((D.phi ^ ∑ z ∈ (vertexPoints (A (π i.label)).system).filter
        fun z => cylinderHeight (atomSurface (π i.label)).surface z ≠ 1,
      pointWeight ((𝓡∂ (2 + 1)).boundary
        (BordismB.cylinder (atomSurface (π i.label)).surface).carrier) z : kˣ) : k)) →
  ∀ (τ₀ : OrderedTriangulation BordismB.ExtendedSurface.empty.surface)
  (G₀ : CobordismGraph
    (S := halfDualSurface D (listSurface (fun i => atomSurface (π i)) l)
      (hV.listTriangulation (fun i => atomSurface (π i)) (fun i => (A (π i)).triangulation) l))
    (S' := halfDualSurface D BordismB.ExtendedSurface.empty τ₀) W'.toBordismB),
  G₀.figure = (datumData D (boundarySystem hJ hbd)
    (joinExponents (((heightLayering hh).system P.isBookMap_bookMap).map η (image_empty η))
      (fun i : ListLeaf l => (A (π i.label)).system)
      (bookExponent w (bindingExponent w (classEdge w)))
      fun i => v (π i.label))).innerFigure →
  ∀ (F₁ : CobordismGraph (S := DecoratedSurface.empty)
      (S' := halfDualSurface D (listSurface (fun i => atomSurface (π i)) l)
        (hV.listTriangulation (fun i => atomSurface (π i)) (fun i => (A (π i)).triangulation) l))
      (listFilling (fun i => memberFilling (π i)) l).toBordismB)
    (T₀ : CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C))
      (S' := DecoratedSurface.empty) X.toBordismB),
    F₁.figure = leafFigure (fun i => memberFilling (π i)) l (fun i => (G i).figure) →
    T₀.support = j₁ '' F₁.support ∪ j '' G₀.support →
    {z ∈ T₀.figure.1 | z.1 ∉
        range (j₁ ∘ (listFilling (fun i => memberFilling (π i)) l).toBordismB.outEnd)} =
      (F₁.figure.map j₁).1 ∪ (G₀.figure.map j).1 →
    T₀.figure.2 = (F₁.figure.map j₁).2 ∪ (G₀.figure.map j).2 →
    ∀ {q : ℕ} (e : Fin q ≃ ListLeaf l), StrictMono (a ∘ e) →
    systemFactor D (boundarySystem hJ hbd) * closedValue Z.map Z.unit
        (⟨X.toBordismB, T₀, X.weight⟩ :
          DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
            DecoratedSurface.empty) =
      anomalyFactor k θ' r' X.weight * (ReshetikhinTuraev.surgeryFactor k θ' r'
          (ReshetikhinTuraev.braidClosureValue.signature w) P.m *
        ∑ col : Fin P.m → TensorCat.SimpleClass C', (∏ s, ribbonScalarDim k θ' (col s).out) *
          endScalar k (ribbonTrace θ'
            (eqToHom (congrArg slotsObj
                (slotColours_symm ec fun s => (col s).out)).symm ≫
              slotBraid w (slotColours ec fun s => (col s).out) ≫
              windowsOp (a ∘ e) (fun s => π (e s).label)
                (fun s => n - π (e s).label - a (e s))
                (fun s => by have := hL.lt (e s); simp only [Function.comp_apply]; omega)
                (slotColours ec fun s => (col s).out)
                fun s => F (π (e s).label) (G (e s)) fun i => col (ec.symm (Component.mk w
                  ⟨i + a (e s), by have := hL.lt (e s); have := i.isLt; omega⟩)))))

/-- A closed bordism has no boundary. -/
theorem boundary_eq_empty_of_closed
    (X : BordismB BordismB.ExtendedSurface.empty.surface BordismB.ExtendedSurface.empty.surface) :
    (𝓡∂ (2 + 1)).boundary X.carrier = ∅ := by
  rw [X.boundary_eq, eq_empty_of_isEmpty {p : _ | _}, image_empty, image_empty, union_empty]

open scoped Classical in
omit [IsAlgClosed k] [MonoidalPreadditive C'] [MonoidalLinear k C'] in
/-- **Complements of lenses have systems of the right numbers when those numbers are right.** -/
theorem hasLensSystems_of_numbers {θ' : 𝟭 C' ≅ 𝟭 C'} {r' : k} (hV : IsStateSum D Z V)
    (A : ∀ g, RegionCollar (hδ g) (hK₀ g))
    {v : ∀ g, Fin (A g).system.card → Fin 4 → Fin 4 → ℕ}
    (hv : ∀ g, ∀ z ∈ (A g).system.edgeCentres, centreShare (A g).system (v g) z = collarShare g z)
    {F : ∀ g, CobordismGraph (S := DecoratedSurface.empty)
      (S' := D.dualSurface (atomSurface g) (A g).triangulation) (memberFilling g).toBordismB →
        ∀ x : Fin g → TensorCat.SimpleClass C',
          slotsObj (fun j => ((x j).outᘁ : C')) ⟶ slotsObj fun j => ((x j).outᘁ : C')}
    (hnum : HasLeafNumbers hV θ' r' A v F) :
    HasLensSystems hV θ' r' (fun g => (A g).triangulation) δ K₀ (h₀ := h₀) F := by
  intro I π l G X _ n w _ P a s hn hs ha hsep hinj hL K b c h κ χ ρ Φ hc hcb hcF hχ hone hzero hΦ
    hprof hκh hK W' j hW j₁ hj hplace ec hec τ₀
  obtain ⟨sh, slack, Ch, hCh⟩ := hnum π l G X n w P a s hn hs ha hsep hinj hL K b c h κ χ ρ Φ hc
    hcb hcF hχ hone hzero hΦ hprof hκh hK W' j hW j₁ hj hplace ec hec
  obtain ⟨Cs, hts, hh, η, τ', rad, hT, hrad⟩ := P.exists_timed Ch.straightening
  obtain ⟨ℓ, hℓ, lev, hlev, col, f, β, att, hJ, hbd, hcol, hjf, hjβ, hreg, hfac, G₀, hg, hfree,
      hG₀⟩ :=
    FurtherProofs.Orbifold.exists_lensSystem A v hv hV hΦ hprof hc hcF hzero hone hcb hχ hκh
      (boundary_eq_empty_of_closed X.toBordismB) hW hT Ch.straightening τ₀
  exact ⟨boundarySystem hJ hbd, G₀, hg, hfree, fun F₁ T₀ hF hsup h₁ h₂ q e he =>
    hCh Cs hts hh η τ' rad hT hrad ℓ hℓ lev hlev col f β att hJ hbd hcol hjf hjβ hreg hfac τ₀ G₀
      hG₀ F₁ T₀ hF hsup h₁ h₂ e he⟩

/-- **Partners from the numbers of the systems of lenses**: for some references of the genera and
all their collars with weights, some operators of the graphs in the members give the systems the
right numbers when the weights of the collars are those of the layers on their tetrahedra. -/
theorem hasPartners_of_numbers {θ' : 𝟭 C' ≅ 𝟭 C'} {r' : k} [IsIdempotentComplete C]
    (hC : TensorCat.IsModular k θ) (hr : r ^ 2 = TensorCat.premodularDim k θ)
    (hθ' : TensorCat.IsModular k θ') (hr' : r' ^ 2 = TensorCat.premodularDim k θ')
    (hV : IsStateSum D Z V)
    (hcomp : ∀ {S S' S'' : BordismB.ExtendedSurface} (W : BordismB.ExtendedBordismB S S')
      (W' : BordismB.ExtendedBordismB S' S'') (X : BordismB.ExtendedBordismB S S'')
      (j₁ : W.toBordismB.carrier → X.toBordismB.carrier)
      (j₂ : W'.toBordismB.carrier → X.toBordismB.carrier), W.IsGluing W' X j₁ j₂ →
      ∀ τ σ τ', V W τ σ ≫ V W' σ τ' = V X τ τ')
    (Z' : RTTheory k θ' r') (hδ : ∀ g, IsRegionPattern g (δ g))
    (hK₀ : ∀ g, IsRegionChart (h₀ g) (δ g) (K₀ g))
    (hnum : ∀ (A : ∀ g, RegionCollar (hδ g) (hK₀ g))
      (v : ∀ g, Fin (A g).system.card → Fin 4 → Fin 4 → ℕ),
      (∀ g, ∀ z ∈ (A g).system.edgeCentres, centreShare (A g).system (v g) z = collarShare g z) →
      (∀ g x c, v g (layerTetrahedron (hδ g) (hK₀ g) x c) = layerExponent x c) →
      ∃ F : ∀ g, CobordismGraph (S := DecoratedSurface.empty)
          (S' := D.dualSurface (atomSurface g) (A g).triangulation) (memberFilling g).toBordismB →
            ∀ x : Fin g → TensorCat.SimpleClass C',
              slotsObj (fun j => ((x j).outᘁ : C')) ⟶ slotsObj fun j => ((x j).outᘁ : C'),
        HasLeafNumbers hV θ' r' A v F) : HasPartners hV Z' := by
  have A : ∀ g, RegionCollar (hδ g) (hK₀ g) := fun g => (exists_regionCollar _ _).some
  choose v hlayer hv using fun g => (A g).exists_layerWeights
  obtain ⟨F, hF⟩ := hnum A v hv hlayer
  exact hasPartners_of_lenses hC hr hθ' hr' hV hcomp Z' _ hδ hK₀ F
    (hasLensSystems_of_numbers hV A hv hF)

end FieldTheoryResults.Orbifold

end
