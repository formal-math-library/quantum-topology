/-
Systems on the complements of placed books from systems on the complements of lenses.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.FromBooks
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Closed.MemberNumber
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Front.Model.Member
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.ComplementExists
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.PlacedLens

/-!
# Placed books have systems when lenses have

To every family of operators on the slots of the members belongs a combination of graphs in them,
whose numbers in books with thin members are sums of traces of braids with the operators on their
windows.  Thin placed members go by an oriented diffeomorphism onto the levels inside the lenses
of a layout.  So placed books have systems as soon as the complements of lenses have systems
whose numbers are those sums.

## Main definitions

* `FieldTheoryResults.Orbifold.HasLensSystems`: complements of lenses have systems of these numbers.

## Main results

* `FieldTheoryResults.Orbifold.exists_bookSystems_of_lenses`: combinations with systems for placed books.
* `FieldTheoryResults.Orbifold.hasPartners_of_lenses`: partners from systems on the complements of lenses.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR DefectTQFT DefectTQFT.TetraSystem TensorCat
open Set Function Filter Topology
open Braid Braid.ClosedBraid DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook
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
  [Fintype (TensorCat.SimpleClass C')] {θ' : 𝟭 C' ≅ 𝟭 C'} {r' : k}

open scoped Classical in
/-- **Complements of lenses have systems.**  In every book with a layout of regions, with lenses
of the decompositions `δ` and members on the levels inside them, the regions with their two
neighbours separated as in a placed book, the complement of the members has a glued system whose
number is the anomaly factor times the surgery sum of the second category with the operators `F`
of the graphs at the windows of the regions. -/
def HasLensSystems (hV : IsStateSum D Z V) (θ' : 𝟭 C' ≅ 𝟭 C') (r' : k)
    (σ : ∀ g, OrderedTriangulation (atomSurface g).surface)
    (δ : ∀ g, RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)) (K₀ : ℕ → ℝ × ℝ × ℝ → ℂ)
    {h₀ : ∀ g, 1 + g ≤ g + 2} (F : ∀ g, CobordismGraph (S := DecoratedSurface.empty)
      (S' := D.dualSurface (atomSurface g) (σ g)) (memberFilling g).toBordismB →
        ∀ x : Fin g → TensorCat.SimpleClass C',
          slotsObj (fun j => ((x j).outᘁ : C')) ⟶ slotsObj fun j => ((x j).outᘁ : C')) : Prop :=
  ∀ {I : Type v} (π : I → ℕ) (l : FreeMagma (Option I))
  (G : ∀ i : ListLeaf l, CobordismGraph (S := DecoratedSurface.empty)
    (S' := D.dualSurface (atomSurface (π i.label)) (σ (π i.label)))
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
  (K : ListLeaf l → ℝ × ℝ × ℝ → ℂ) (b c h κ : ℝ) (χ : ℝ → ℝ) (ρ : C(SurgeryHQFT.OpenBook.page n, ℝ))
  (Φ : ∀ i : ListLeaf l, C(closedRounded (π i.label), X.toBordismB.carrier)),
  0 < c → c ≤ b → (Stages.bookFlips w).length * c + DefectTQFT.MoveBall.rate ≤ 1 / 2 →
  ContDiff ℝ ∞ χ → (∀ s, s ≤ c / 2 → χ s = 1) → (∀ s, c ≤ s → χ s = 0) →
  IsLensFamily P hL (fun i => δ (π i.label)) K b κ ρ Φ → IsLensProfile ρ χ h →
  κ * Real.sqrt Canon.HandlebodyProfile.edge < h →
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
  ∀ τ : OrderedTriangulation BordismB.ExtendedSurface.empty.surface,
  ∃ (T : TetraSystem W'.toBordismB.carrier ((𝓡∂ (2 + 1)).boundary W'.toBordismB.carrier))
    (G₀ : CobordismGraph
      (S := halfDualSurface D (listSurface (fun i => atomSurface (π i)) l)
        (hV.listTriangulation (fun i => atomSurface (π i)) (fun i => σ (π i)) l))
      (S' := halfDualSurface D BordismB.ExtendedSurface.empty τ) W'.toBordismB),
    IsGluedValue
        (S := halfDualSurface D (listSurface (fun i => atomSurface (π i)) l)
          (hV.listTriangulation (fun i => atomSurface (π i)) (fun i => σ (π i)) l))
        (S' := halfDualSurface D BordismB.ExtendedSurface.empty τ)
        (V := W'.toBordismB) D Z W'.weight T
        (systemFactor D T • Z.map (⟨W'.toBordismB, G₀, W'.weight⟩ :
          DecoratedCobordism
            (halfDualSurface D (listSurface (fun i => atomSurface (π i)) l)
              (hV.listTriangulation (fun i => atomSurface (π i)) (fun i => σ (π i)) l))
            (halfDualSurface D BordismB.ExtendedSurface.empty τ))) ∧
    freeFaces T = (⋃ i : ListLeaf l, range
      fun s : (reversedEnd (σ (π i.label))).toTriangulation.Simplex 2 =>
        W'.toBordismB.inEnd ∘ ListLeaf.surfaceMap (fun i => atomSurface (π i)) l i ∘
          s.toSingular) ∧
    ∀ (F₁ : CobordismGraph (S := DecoratedSurface.empty)
        (S' := halfDualSurface D (listSurface (fun i => atomSurface (π i)) l)
          (hV.listTriangulation (fun i => atomSurface (π i)) (fun i => σ (π i)) l))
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
      systemFactor D T * closedValue Z.map Z.unit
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

open scoped Classical in
/-- **Combinations with systems for placed books**, from systems on the complements of lenses. -/
theorem exists_bookSystems_of_lenses (hθ' : TensorCat.IsModular k θ')
    (hr' : r' ^ 2 = TensorCat.premodularDim k θ') (Z' : RTTheory k θ' r') (hV : IsStateSum D Z V)
    (σ : ∀ g, OrderedTriangulation (atomSurface g).surface)
    {δ : ∀ g, RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)} {K₀ : ℕ → ℝ × ℝ × ℝ → ℂ}
    (hδ : ∀ g, IsRegionPattern g (δ g))
    (hK₀ : ∀ g, IsRegionChart (reference_le g) (δ g) (K₀ g))
    (F : ∀ g, CobordismGraph (S := DecoratedSurface.empty)
      (S' := D.dualSurface (atomSurface g) (σ g)) (memberFilling g).toBordismB →
        ∀ x : Fin g → TensorCat.SimpleClass C',
          slotsObj (fun j => ((x j).outᘁ : C')) ⟶ slotsObj fun j => ((x j).outᘁ : C'))
    (hlens : HasLensSystems hV θ' r' σ δ K₀ (h₀ := reference_le) F) :
    ∃ (ι : ∀ g, (memberFilling g).toBordismB.carrier → EuclideanSpace ℝ (Fin 3))
      (U : ℕ → Set (EuclideanSpace ℝ (Fin 3)))
      (n : ∀ g, CobordismGraph (S := DecoratedSurface.empty)
        (S' := D.dualSurface (atomSurface g) (σ g)) (memberFilling g).toBordismB → ℕ)
      (c : ∀ g (G : CobordismGraph (S := DecoratedSurface.empty)
        (S' := D.dualSurface (atomSurface g) (σ g)) (memberFilling g).toBordismB),
        Fin (n g G) → k)
      (G' : ∀ g (G : CobordismGraph (S := DecoratedSurface.empty)
        (S' := D.dualSurface (atomSurface g) (σ g)) (memberFilling g).toBordismB),
        Fin (n g G) → CobordismGraph (S := DecoratedSurface.empty)
        (S' := DecoratedSurface.ofExtended (C := C') (atomSurface g))
        (memberFilling g).toBordismB),
      (∀ g, IsMemberModel (memberFilling g) (max g 1) (ι g) (U g)) ∧
      HasBookSystems hV Z' σ memberFilling (fun g => max g 1) ι n c G' := by
  choose ι U hmodel hinj hΘ hO using fun g => exists_isMemberModel (hδ g) (hK₀ g)
  choose Θ hιΘ hΘ' using hΘ
  choose O t X₀ X₁ Y₀ Y₁ r₁ r₂ hOo hOι hloc ht hr₁ hr₂ hr₂' hX₀ hX₀₁ hX₁ hY₀ hYr hrY hY₁ hslot
    hbox using hO
  have hne : ∀ g, Nonempty (memberFilling g).toBordismB.carrier := fun g =>
    (inferInstance : Nonempty (SkeinStructure.GraphBasis.Model.surface g).carrier).map
      (memberFilling g).toBordismB.outEnd
  choose n c G' hG' using fun g G =>
    have := hne g
    exists_memberCombination hθ' (S₁ := DecoratedSurface.empty)
      (S₂ := DecoratedSurface.ofExtended (C := C') (atomSurface g))
      rfl rfl (W := (memberFilling g).toBordismB) (hinj g) (hOo g) (hOι g) (hloc g) (ht g)
      ⟨hr₁ g, hYr g, hrY g⟩ ⟨hr₂ g, hr₂' g⟩ ⟨hX₀ g, hX₀₁ g, hX₁ g⟩ ⟨hY₀ g, hY₁ g⟩ (hslot g)
      (hbox g) (F g G)
  refine ⟨ι, U, n, c, G', hmodel, ?_⟩
  intro I π l G X _ w₀ w _ P a s hw₀ hs ha hsep hcomp
  replace ha : ∀ i, s < a i ∧ a i + max (π i.label) 1 < w₀ := ha
  replace hsep : ∀ i i', i ≠ i' → a i + max (π i.label) 1 + 1 < a i' ∨
      a i' + max (π i'.label) 1 + 1 < a i := hsep
  -- the layout
  have hL : IsRegionLayout w (fun i : ListLeaf l => π i.label) a := by
    refine ⟨fun i => by have := ha i; omega, fun i => by have := ha i; omega, fun i i' hii' => ?_,
      fun i p p' hp₁ hp₂ hp'₁ hp'₂ hpp => ?_⟩
    · rcases hsep i i' hii' with h | h
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    · refine hcomp (Or.inr ⟨i, ?_⟩) (Or.inr ⟨i, ?_⟩) ((Component.mk_eq_mk_iff w p p').2 hpp)
      · show (p : ℕ) ∈ Icc (a i - 1) (a i + max (π i.label) 1)
        exact ⟨by omega, by omega⟩
      · show (p' : ℕ) ∈ Icc (a i - 1) (a i + max (π i.label) 1)
        exact ⟨by omega, by omega⟩
  have hwin : ∀ (i : ListLeaf l), ∀ p ∈ levelSolid (π i.label)
      (Canon.StandardCollar.level (π i.label) / 2),
      scaleNormal 0 (Θ (π i.label) (Skein.ofCoords3 p)) ∈ holedRect (max (π i.label) 1) := by
    intro i p hp
    obtain ⟨x, rfl⟩ : p ∈ range (Model.toSpace (π i.label)) := by
      rw [SkeinStructure.GraphBasis.Model.range_toSpace]; exact hp
    rw [← hιΘ]
    exact (hmodel _).shadow_mem x
  obtain ⟨K, b, c₀, h, κ, χ, ρ, Φ, hc, hcb, hcF, hχ, hone, hzero, hΦ, hprof, hκh, hW, hΨ⟩ :=
    exists_placedLenses P hL (fun i => max (π i.label) 1)
      (fun i => by have := ha i; omega) (fun i => hδ (π i.label)) (fun i => hK₀ (π i.label))
      (fun i => half_pos (Canon.StandardCollar.level_spec (π i.label)).1)
      (fun i => hΘ' (π i.label)) hwin
  -- the numbers of the second theory
  obtain ⟨ec, hec, hA⟩ := eventually_sum_closedValue_members hθ' hr' Z'
    (N := fun i => memberFilling (π i)) (m := fun i => max (π i) 1) (ι := fun i => ι (π i))
    (fun i x => (hmodel _).shadow_mem x) P (g := fun i => π i.label)
    (fun i => show a i + max (π i.label) 1 ≤ w₀ by have := ha i; omega)
    (fun i => show a i + π i.label ≤ w₀ by have := ha i; omega)
    (fun i i' hii' => by
      rcases hsep i i' hii' with h | h
      · exact Or.inl (by omega)
      · exact Or.inr (by omega))
    (fun i => F (π i.label) (G i)) (fun i => c (π i.label) (G i))
    (fun i f => (G' (π i.label) (G i) f).figure) fun i => hG' (π i.label) (G i)
  -- the leaves in the order of their windows
  obtain ⟨q, e, he⟩ : ∃ (q : ℕ) (e : Fin q ≃ ListLeaf l), StrictMono (a ∘ e) := by
    let e₀ := (Fintype.equivFin (ListLeaf l)).symm
    refine ⟨_, (Tuple.sort (a ∘ e₀)).trans e₀,
      (Tuple.monotone_sort (a ∘ e₀)).strictMono_of_injective ?_⟩
    have ha' : Function.Injective a := fun i i' e' => by
      by_contra hne'
      rcases hsep i i' hne' with h | h <;> omega
    exact (ha'.comp e₀.injective).comp (Tuple.sort (a ∘ e₀)).injective
  refine Eventually.frequently ?_
  filter_upwards [hΨ, hA] with ε ⟨Ψ, hΨo, hΨp⟩ hε W j₁ j₂ hj hplace
  have hplace' : ∀ (i : ListLeaf l)
      (x : (SkeinStructure.GraphBasis.Model.bordism (π i.label)).carrier)
      (hx : Model.toSpace (π i.label) x ∈ closedRounded (π i.label)),
      Ψ (j₁ (ListLeaf.map (fun i => memberFilling (π i)) l i x)) = Φ i ⟨_, hx⟩ := fun i x hx => by
    rw [hplace, hιΘ]
    refine hΨp i ⟨_, hx⟩ ?_
    show Model.toSpace (π i.label) x ∈ SkeinStructure.GraphBasis.Model.solid (π i.label)
    rw [← SkeinStructure.GraphBasis.Model.range_toSpace]
    exact mem_range_self x
  obtain ⟨W', -, j, hcompl, hj'⟩ := exists_isLensComplement (G := π) hj Ψ hΨo hΦ.injective
    (fun i p hp => hΦ.exists_isLocalDiffeomorphAt i hp)
    (fun i i' y y' hy => hΦ.eq_of_apply_eq hy) hplace'
  refine HasComplementSystem.of_diffeomorph (X' := X) Ψ hΨo rfl ?_
  have hjΨ : (listFilling (fun i => memberFilling (π i)) l).IsGluing W' X (Ψ ∘ j₁) j := by
    have h := isGluing_of_equiv_closed hj' Ψ hΨo rfl
    rwa [show Ψ ∘ Ψ.symm ∘ j = j from funext fun x => Ψ.apply_symm_apply _] at h
  refine ⟨W', j, hjΨ, fun τ => ?_⟩
  obtain ⟨T, G₀, hg, hfree, hnum⟩ :=
    hlens π l G X w₀ w P a s hw₀ hs ha hsep hcomp hL K b c₀ h κ χ ρ Φ hc hcb hcF hχ hone
    hzero hΦ hprof hκh hW W' j hcompl _ hjΨ hplace' ec hec τ
  refine ⟨T, G₀, hg, hfree, fun F₁ T₀ hF hsup h₁ h₂ T₁ hT₁ => ?_⟩
  rw [hnum F₁ T₀ hF hsup h₁ h₂ e he]
  -- back by the diffeomorphism
  have hback : CGP.IsBordismEquiv X.toBordismB X.toBordismB Ψ.symm := ⟨hΨo.diffeomorph_symm,
    ⟨1, one_pos, fun p _ => isEmptyElim (α := BordismB.ExtendedSurface.empty.surface.carrier) p.2⟩,
    ⟨1, one_pos, fun p _ => isEmptyElim (α := BordismB.ExtendedSurface.empty.surface.carrier) p.2⟩⟩
  have hd₁ := hj.1.contMDiff_left.mdifferentiable (n := ∞) (by simp)
  have hdΨ : MDifferentiable (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) Ψ :=
    Ψ.contMDiff.mdifferentiable (by simp)
  refine (hε j₁ hd₁ hplace (fun f => (T₁ f).map Ψ.symm hback) (fun f => ?_) e he).symm.trans
    (Finset.sum_congr rfl fun f _ => congrArg (_ * ·) ?_)
  rotate_left
  · exact (congrArg (fun f => Z'.unit.inv.hom ((ModuleCat.Hom.hom (Z'.unit.hom ≫ f)) (1 : k)))
      (Z'.isGraphTQFT.1.map_congr ⟨X.toBordismB, T₁ f, X.weight⟩
        ⟨X.toBordismB, (T₁ f).map Ψ.symm hback, X.weight⟩
        ⟨Ψ.symm, hback, ((T₁ f).figure_map Ψ.symm hback).symm, rfl⟩)).symm
  · refine ((T₁ f).figure_map Ψ.symm hback).trans ?_
    rw [hT₁ f, BordismFigure.map_map_eq (Ψ ∘ j₁) Ψ.symm _ (hdΨ.comp hd₁)
      (Ψ.symm.contMDiff.mdifferentiable (by simp)),
      show Ψ.symm ∘ Ψ ∘ j₁ = j₁ from funext fun x => Ψ.symm_apply_apply _]

/-- **Partners from complements of lenses.** -/
theorem hasPartners_of_lenses [IsIdempotentComplete C] (hC : TensorCat.IsModular k θ)
    (hr : r ^ 2 = TensorCat.premodularDim k θ) (hθ' : TensorCat.IsModular k θ')
    (hr' : r' ^ 2 = TensorCat.premodularDim k θ') (hV : IsStateSum D Z V)
    (hcomp : ∀ {S S' S'' : BordismB.ExtendedSurface} (W : BordismB.ExtendedBordismB S S')
      (W' : BordismB.ExtendedBordismB S' S'') (X : BordismB.ExtendedBordismB S S'')
      (j₁ : W.toBordismB.carrier → X.toBordismB.carrier)
      (j₂ : W'.toBordismB.carrier → X.toBordismB.carrier), W.IsGluing W' X j₁ j₂ →
      ∀ τ σ τ', V W τ σ ≫ V W' σ τ' = V X τ τ')
    (Z' : RTTheory k θ' r') (σ : ∀ g, OrderedTriangulation (atomSurface g).surface)
    {δ : ∀ g, RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)} {K₀ : ℕ → ℝ × ℝ × ℝ → ℂ}
    (hδ : ∀ g, IsRegionPattern g (δ g))
    (hK₀ : ∀ g, IsRegionChart (reference_le g) (δ g) (K₀ g))
    (F : ∀ g, CobordismGraph (S := DecoratedSurface.empty)
      (S' := D.dualSurface (atomSurface g) (σ g)) (memberFilling g).toBordismB →
        ∀ x : Fin g → TensorCat.SimpleClass C',
          slotsObj (fun j => ((x j).outᘁ : C')) ⟶ slotsObj fun j => ((x j).outᘁ : C'))
    (hlens : HasLensSystems hV θ' r' σ δ K₀ (h₀ := reference_le) F) : HasPartners hV Z' := by
  obtain ⟨ι, U, n, c, G', hι, hb⟩ := exists_bookSystems_of_lenses hθ' hr' Z' hV σ hδ hK₀ F hlens
  exact hasPartners_of_books hC hr hV hcomp Z' σ ι U n c G' hι hb

end FieldTheoryResults.Orbifold

end
