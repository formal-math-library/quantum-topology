/-
The numbers at the leaves of lens systems from references and absorbing excursions.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.BookSide
import Canon.DefectTQFT.Orbifold.Closure.Proofs.GaussTrace
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafNumbers
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Closed.BookWindowsAbsorbed
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Closed.LeafFamily
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.SweepRegion

/-!
# The numbers at the leaves

The surgery sum of a book with references in its regions becomes, once the closed row is absorbed
by the excursions, the surgery sum of the category of bimodules with crossings with the
compressions of the values of the references.  So lens systems have the right numbers as soon as
every graph in a member has a reference with a value round the two loops of its region.

## Main results

* `FurtherProofs.Orbifold.exists_hasLeafNumbers`: the numbers at the leaves.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR DefectTQFT DefectTQFT.TetraSystem TensorCat
open Set Function BraidedCategory Autonomous Filter Topology
open DefectTQFT.SpecialOrbifoldDatum
open DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (bookSchedule bookLayering bookFlips bookWord)
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (BookShears BookChoices BookScene)
open ReshetikhinTuraev (Component anomalyFactor)
open TangleB.RibbonCat (signedObj)
open FieldTheoryResults.Orbifold
open RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FurtherProofs.Orbifold

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory
  CrossingObject.rightRigidCategory CrossingObject.monoidalPreadditive
  CrossingObject.monoidalLinear

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsIdempotentComplete C]
  {θ : 𝟭 C ≅ 𝟭 C} {r : k} {D : SpecialOrbifoldDatum k θ} {Z : RTTheory k θ r} {V : StateValues D Z}
  {δ : ∀ g, RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)} {K₀ : ℕ → ℝ × ℝ × ℝ → ℂ}
  {h₀ : ∀ g, 1 + g ≤ g + 2} {hδ : ∀ g, IsRegionPattern g (δ g)}
  {hK₀ : ∀ g, IsRegionChart (h₀ g) (δ g) (K₀ g)}

open scoped Classical in
/-- **The numbers at the leaves**, when the excursions absorb the closing of a row and every graph
in a member has a reference whose value is an operator with the two loops round it. -/
theorem exists_hasLeafNumbers (hC : IsModular k θ) (hr : r ^ 2 = premodularDim k θ)
    (hD : D.IsSimple) [Fintype (TensorCat.SimpleClass D.CrossingObject)] (hV : IsStateSum D Z V)
    (A : ∀ g, RegionCollar (hδ g) (hK₀ g))
    (v : ∀ g, Fin (A g).system.card → Fin 4 → Fin 4 → ℕ)
    (habs : ∀ {n : ℕ}, 2 ≤ n → ∀ (w : List (Fin (n - 1) × Bool)) (sl : Fin n → C)
      (hj : (Stages.excursion (Stages.allLetters n)).length ≤ (bookWord w).length),
      rowClose D (stageSlots w sl (Stages.excursion (Stages.allLetters n)).length) ≫ rowOpen D _ ≫
          lettersOp θ D.T sl (pageFlips D w) _ hj =
        lettersOp θ D.T sl (pageFlips D w) _ hj)
    (hleaf : ∀ g (G : CobordismGraph (S := DecoratedSurface.empty)
        (S' := D.dualSurface (atomSurface g) (A g).triangulation) (memberFilling g).toBordismB),
      ∃ (w₀ : List (Fin (g + 2 - 1) × Bool)) (s₀ : BookShears w₀) (sk : ℝ)
        (C₀ : BookChoices s₀ sk) (E₀ : BookScene C₀) (t₀ : ℝ) (F₀ : Figure C)
        (D₀ : ∀ sl : Fin g → C, Diagram (blockBoundary D.T sl) (blockBoundary D.T sl)),
        IsLeafReference D (A g) (v g) G E₀ t₀ F₀ D₀ ∧
        ∀ sl : Fin g → C, ∃ E : restBlock D (fun i => ((sl i)ᘁ : C)) ⟶
            restBlock D (fun i => ((sl i)ᘁ : C)),
          regionValue hC.1.2 D.T sl (D₀ sl) = (restWord D sl).hom ≫
            ((blockWeight D (fun i => ((sl i)ᘁ : C)) 0 ≪≫
                blockWeight D (fun i => ((sl i)ᘁ : C)) 1).hom ≫
              restLoop D (fun i => ((sl i)ᘁ : C)) 0
                (restLoop D (fun i => ((sl i)ᘁ : C)) 1 E) ≫
              (blockWeight D (fun i => ((sl i)ᘁ : C)) 0 ≪≫
                blockWeight D (fun i => ((sl i)ᘁ : C)) 1).inv) ≫ (restWord D sl).inv) :
    letI : RigidCategory D.CrossingObject := BraidedCategory.rigidCategoryOfRightRigidCategory
    ∃ F : ∀ g, CobordismGraph (S := DecoratedSurface.empty)
        (S' := D.dualSurface (atomSurface g) (A g).triangulation) (memberFilling g).toBordismB →
          ∀ x : Fin g → TensorCat.SimpleClass D.CrossingObject,
            slotsObj (fun j => ((x j).outᘁ : D.CrossingObject)) ⟶
              slotsObj fun j => ((x j).outᘁ : D.CrossingObject),
      HasLeafNumbers hV (orbifoldTwist D) (D.sqrtDim r) A v F := by
  classical
  let _ : RigidCategory D.CrossingObject := BraidedCategory.rigidCategoryOfRightRigidCategory
  have := hC.1.1
  obtain ⟨hfin, -⟩ := hC.2
  let _ : Fintype (TensorCat.SimpleClass C) := Fintype.ofFinite _
  obtain ⟨ed, T, _, ι, p, htot, hfam⟩ := exists_leafFamily (D := D) hC hD
  choose w₀ s₀ sk C₀ E₀ t₀ F₀ D₀ hR hE using hleaf
  choose E hE using hE
  let band : ℕ → k := fun g => ((D.phi ^ ∑ z ∈ (FieldTheoryResults.Orbifold.vertexPoints (A g).system).filter
    fun z => FieldTheoryResults.Orbifold.cylinderHeight (atomSurface g).surface z ≠ 1,
      pointWeight ((𝓡∂ (2 + 1)).boundary
        (BordismB.cylinder (atomSurface g).surface).carrier) z : kˣ) : k)
  choose F hF using fun g (G : CobordismGraph (S := DecoratedSurface.empty)
      (S' := D.dualSurface (atomSurface g) (A g).triangulation) (memberFilling g).toBordismB) =>
    hfam (((D.phi ^ 4)⁻¹ : kˣ) : k) (band g) fun c => regionCoupon D _ (E g G fun j => (c j).out)
  refine ⟨F, ?_⟩
  intro I π l G X _ n w _ P a s hn hs ha hsep hinj hL K b c h κ χ ρ Φ hc hcb hcF hχ hone hzero hΦ
    H hκh hK W' j hW j₁ hj hplace ec hec
  obtain ⟨sh, slack, Ch, hCh⟩ := exists_bookSide hC hr hV A v π l G
    (fun i => hR (π i.label) (G i)) P (fun i => by have := ha i; omega)
    (fun i i' hlt => by
      have := hsep i i' fun hii => hlt.ne (congrArg a hii)
      omega)
    hc hcF hχ hone hzero hΦ H hκh hK ec hec
  refine ⟨sh, slack, Ch, ?_⟩
  intro Cs hts hh η τ' rad hT hrad ℓ hℓ lev hlev colm f β att hJ hbd hcol hjf hjβ hreg hfac τ₀ G₀
    hG₀ F₁ T₀ hF₁ hsup h₁ h₂ q e he
  obtain ⟨Vop, hclosed, hVop⟩ := hCh Cs hts hh η τ' rad hT hrad hW hj.1 hplace hℓ hlev hJ hbd hjf
    hjβ hreg τ₀ G₀ hG₀ F₁ T₀ hF₁ hsup h₁ h₂ e he
  have hg := gaussSum_relation_of_excursion hC hr hD habs
  have hsys : systemFactor D (boundarySystem hJ hbd) =
      ((D.phi ^ 4 : kˣ) : k) ^ (P.m + 3) * ∏ i : ListLeaf l, band (π i.label) := by
    rw [hfac]
    refine congrArg (· * _) ?_
    exact (systemFactor_map D η _).trans
      (systemFactor_system P hh rfl D ec)
  -- the operators behind the contractions of the regions
  let sl : (Fin P.m → TensorCat.SimpleClass C) → Fin n → TensorCat.SimpleClass C :=
    fun col i => col (ec.symm (Component.mk w i))
  let Bk : ∀ col, _ := fun col : Fin P.m → TensorCat.SimpleClass C =>
    bookOp θ D.T (fun i => (sl col i).out)
      (fun i => congrArg (fun c => (col (ec.symm c)).out) (Component.mk_strandPerm w i))
      (fun m => datumCoupon D (bookFlips w)[m.1].positive
        (bookExponent w (bindingExponent w (classEdge w)) m))
  have hbook' : ∀ col, Bk col = bookOp θ D.T (fun i => (sl col i).out)
      (fun i => congrArg (fun c => (col (ec.symm c)).out) (Component.mk_strandPerm w i))
      (pageFlips D w) ≫
    rowLines (bindingWeight w D (rowChoice w (classSlot w))) fun i => (sl col i).out :=
    fun col => by
    rw [bookOp_rowLines θ hn]
    exact congrArg (bookOp θ D.T _ _) (funext fun j => datumCoupon_bookExponent D w _ j)
  let win : ∀ col (t : Fin q), slotsObj (fun i : Fin (π (e t).label + 2) =>
      pipeObject D (((sl col ⟨i + (a (e t) - 1), by have := ha (e t); omega⟩).out)ᘁ : C)) ⟶
    slotsObj (fun i : Fin (π (e t).label + 2) =>
      pipeObject D (((sl col ⟨i + (a (e t) - 1), by have := ha (e t); omega⟩).out)ᘁ : C)) :=
    fun col t => layeredWindowOp D _ (E _ (G (e t)) fun m => (sl col
      ⟨(m + 1) + (a (e t) - 1), by have := ha (e t); omega⟩).out)
  have hV' : ∀ col, ∃ V' : listObj signedObj (rowWord D.T fun i => (sl col i).out) ⟶
      listObj signedObj (rowWord D.T fun i => (sl col i).out),
      V' ≫ rowClose D (fun i => (sl col i).out) = rowClose D _ ≫ (D.Tᘁ : C) ◁ (D.Tᘁ : C) ◁
        (windowsOp (fun t => a (e t) - 1) (fun t => π (e t).label + 2)
          (fun t => n - (π (e t).label + 2) - (a (e t) - 1))
          (fun t => by have := ha (e t); omega)
          (fun i => pipeObject D (((sl col i).out)ᘁ : C)) (win col)).1 ▷
            (D.T ⊗ (D.T ⊗ 𝟙_ C)) ∧
      Bk col ≫ V' = Bk col ≫ Vop col := by
    intro col
    choose pre post hWd hlen using fun t => exists_sweepWord_region D.T (a (e t))
      (g := π (e t).label) (n := n) (by have := ha (e t); omega) fun i => (sl col i).out
    rw [hbook']
    exact exists_bookWindows D (fun x : TensorCat.SimpleClass C => x.out) hn
      (mk_classSlot w) (sl col) _ (fun t => a (e t)) (fun t => a (e t) - 1)
      (fun t => π (e t).label) _ (fun t => by have := ha (e t); omega)
      (fun t => by have := ha (e t); omega)
      (fun t t' htt => Or.inl (by
        have hlt : a (e t) < a (e t') := he htt
        have := hsep (e t) (e t') (e.injective.ne htt.ne)
        have := ha (e t)
        have := ha (e t')
        omega))
      (fun t c => E _ (G (e t)) fun m => (c m).out) pre post hWd hlen
      ((hVop col pre post hWd hlen).trans (by simp only [hE]; rfl))
  choose V' hV₁ hV₂ using hV'
  refine leafNumber_of_regions hC hD hg ed ι p htot hn w ec
    (fun a sl => letterOp_rowClose_crossing D a sl) (fun sl hj => habs hn w sl hj) hL ha hsep hinj e
    (fun i c => layeredWindowOp D (fun m => ((c m).outᘁ : C))
      (E _ (G i) fun m => (c ⟨m + 1, by omega⟩).out))
    (fun i => band (π i.label)) (fun i => F (π i.label) (G i)) (fun i => hF _ (G i)) hsys
    X.weight (ReshetikhinTuraev.braidClosureValue.signature w) V' hV₁ ?_
  rw [hclosed]
  exact congrArg _ (congrArg _ (Finset.sum_congr rfl fun col _ =>
    congrArg _ (congrArg (fun z => endScalar k (ribbonTrace θ z)) (hV₂ col).symm)))

end FurtherProofs.Orbifold

end
