import Canon.DefectTQFT.TuraevViroOrbifold.Proofs.CMP.Colourings
import Canon.DefectTQFT.TuraevViroOrbifold.Proofs.CMP.GaugeLaws
import Canon.DefectTQFT.TuraevViroOrbifold.Proofs.CMP.Points
import Canon.DefectTQFT.TuraevViroOrbifold.Proofs.DA.SeamKernel
import Canon.DefectTQFT.TuraevViroOrbifold.Proofs.DA.SideColourings
import Canon.DefectTQFT.TuraevViroOrbifold.Proofs.DA.SideFacts
import Canon.DefectTQFT.TuraevViroOrbifold.Proofs.DA.SideRegions
import Canon.Lemmas.DefectTQFT.TrivialRT.Inv.DecoratedFacets
import Canon.Lemmas.DefectTQFT.Bord.Validity
import Canon.Lemmas.DefectTQFT.Orbifold.SideBordisms
import Canon.Lemmas.DefectTQFT.TrivialRT.DA.SphericalModels

/-!
# The two sides of a move have one state sum

With the labels of the datum of a spherical fusion category the state sum of the dual of a side
of a move is a sum over the colourings of the common boundary, of the relative Turaev–Viro sum
of the side at each; these are equal for the two sides.

Everything here serves the proof that Turaev–Viro theory is an orbifold of the trivial
Reshetikhin–Turaev theory.

## Main results

* `DefectTQFT.stateSum_side`: the state sum of the dual of a side.
* `DefectTQFT.stateSum_move`: the two sides have one state sum.
-/

open CategoryTheory MonoidalCategory Finset PreAbstractSimplicialComplex

noncomputable section

universe u v₁ u₁

namespace DefectTQFT

open Diagonal DualCells Comparison

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsAdditiveSpherical k C] {n : ℕ} {S : Fin n → C}
  {hS : ∀ i, IsSimpleObject k (S i)} {ψ : Fin n → kˣ} {φ : kˣ}
  {A : OrbifoldLabels (_root_.trivialRTData k)}


open Classical in
/-- The state sum of a side is a sum over the colourings of the common boundary of its kernels
and of the relative state sums of the side. -/
theorem stateSum_side
    (hψ : ∀ i, PivotalCategoryB.dim (S i) = ((ψ i : k) ^ 2) • 𝟙 (𝟙_ C))
    (hφ : (φ : k) ^ 2 * IsAdditiveSpherical.categoryDim k C = 1)
    (hA2 : (A.label 2 : trivialRTLabel k 3) = ULift.up φ)
    (hA1 : (A.label 1 : trivialRTLabel k 2) = sphericalSurface ψ φ)
    (hA0 : (A.label 0 : trivialRTLabel k 1) = sphericalLine S ψ φ)
    (hpos : IsSphericalPointLabel S hS ψ φ 1 A.pos)
    (hneg : IsSphericalPointLabel S hS ψ φ (-1) A.neg)
    (hS_ne : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hS_all : ∀ X : C, IsSimpleObject k X → ∃ i, Nonempty (X ≅ S i))
    {T : Finset (Fin 5)} (hT : T.Nonempty) (ε : ℤˣ)
    {M : StratifiedComplex (trivialRTLabel k) 1} (hMf : M.faces = ∅)
    {O : StratifiedComplex (trivialRTLabel k) 1} (hO : O = A.seamComplex T ε)
    {K : StratifiedComplex (trivialRTLabel k) 0} (hK : K = A.ballComplex T ε)
    {fi fo : ℕ → ℕ} {μ : ObjectMarking M} {ν : ObjectMarking O} (d : Decoration K fi fo μ ν)
    (hfac : K.HasFacets ((·.image fi) '' M.faces ∪ (·.image fo) '' O.faces))
    (hfi : Set.InjOn fi M.vertices) (hfo : Set.InjOn fo O.vertices)
    (hlin : ∀ t ∈ M.faces, K.label (t.image fi) = M.label t)
    (hlout : ∀ t ∈ O.faces, K.label (t.image fo) = O.label t)
    (hdisj : Disjoint (fi '' M.vertices) (fo '' O.vertices))
    (hone : d.1.IsContractedOnce fi fo M O)
    (hBo : Set.EqOn fo id O.vertices)
    (L : PreAbstractSimplicialComplex (Fin 5)) (hL : L = simplexBoundarySeam 3 T)
    (s : Finset (Fin 5) → ℤˣ)
    (hs : ∀ f ∈ L.faces, f.card = 3 → seamSign 3 T ε f = s f)
    (x : ObjectColouring M) (y : ObjectColouring O) :
    d.1.stateSum fi fo x y =
      ∑ c₀ : Colouring k (simples hS) L (fun _ => (univ : Finset (Fin n))),
        ((φ ^ (-(((univ : Finset (Fin 5)).filter fun v => {v} ∈ L.faces).card : ℤ)) *
            (∏ᶠ e : L.OrdEdge, ψ (c₀.1 e).1)⁻¹ : kˣ) : k) * surfaceKernel ψ φ s y c₀ *
          ∑ c₁ : Colouring k (simples hS) (⊥ : PreAbstractSimplicialComplex (Fin 0))
              (fun _ => (univ : Finset (Fin n))),
            PivotalCategoryB.categoryDim k S ^ (if T.card = 1 then 1 else 0) *
              relativeStateSum k (simples hS) univ
                (simplexBoundaryBall 3 T) (fun _ => univ)
                {p | Function.Injective p ∧ univ.image p ∈ (simplexBoundaryBall 3 T).faces ∧
                  simplexBoundaryOrientation 3 ε (List.ofFn p) = -1}
                L (fun _ => univ) id
                (⊥ : PreAbstractSimplicialComplex (Fin 0)) (fun _ => univ) Fin.elim0 c₁ c₀ := by
  subst hL hO hK
  have : IsEmpty M.faces := Set.isEmpty_coe_sort.2 hMf
  have : IsEmpty (SurfaceCell M) := ⟨fun t => by simpa [hMf] using t.mem_faces⟩
  have : IsEmpty (LineCell M) := ⟨fun t => by simpa [hMf] using t.mem_faces⟩
  have hsurf : ∀ t : SurfaceCell (A.ballComplex T ε), t.label = sphericalSurface ψ φ := fun t => by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, h⟩ := exists_surfaceChain _ _ A t
    exact h.trans hA1
  have hline : ∀ e : LineCell (A.ballComplex T ε), e.label = sphericalLine S ψ φ := fun e => by
    obtain ⟨-, -, -, -, -, -, -, h⟩ := exists_lineChain _ _ A e
    exact h.trans hA0
  have hN : ∀ p : LineCell (A.seamComplex T ε), p.label = sphericalLine S ψ φ := fun p => by
    obtain ⟨-, -, -, -, h⟩ := exists_objectLineChain p
    exact h.trans hA0
  have hdiag := isDiagonal_of_hasFacets hfac hlin hlout hfi hfo hdisj d.1 hsurf hline
    (fun p => isEmptyElim p) hN (fun e v hv => d.turn_isSymmetry e v hv) hone
  have : Finite (simplexBoundaryBall 3 T).OrdEdge := Subtype.finite
  have : Finite (simplexBoundaryBall 3 T).OrdTriangle := Subtype.finite
  have := Fintype.ofFinite (simplexBoundaryBall 3 T).OrdEdge
  have := Fintype.ofFinite (simplexBoundaryBall 3 T).OrdTriangle
  obtain ⟨σ, h4, Ed, hσ, hz, hEd, hsum⟩ := exists_stateSum_eq_sum_colourings (hS := hS)
    hA0 hpos hneg d hdiag (exists_tetrahedron_side T) (reflTransGen_star_side T)
    (fun q => simplexWeight_interiorPair hfac q)
    (fun l l' h hne => exists_lineVertex_side hMf hBo l l' hne h)
  have hP : ∀ τ : (simplexBoundaryBall 3 T).OrdTetrahedron,
      τ.toFun ∈ ({p | Function.Injective p ∧ univ.image p ∈ (simplexBoundaryBall 3 T).faces ∧
          simplexBoundaryOrientation 3 ε (List.ofFn p) = -1} : Set (Fin 4 → Fin 5)) ↔
        simplexBoundaryOrientation 3 ε ((univ.image τ.toFun).sort (· ≤ ·)) = -1 := fun τ => by
    have hmono : StrictMono τ.toFun := Fin.strictMono_iff_lt_succ.2 fun i => by
      fin_cases i
      exacts [τ.2.1, τ.2.2.1, τ.2.2.2.1]
    have hsort : (univ.image τ.toFun).sort (· ≤ ·) = List.ofFn τ.toFun := by
      rw [sort_image_eq_map univ (hmono.strictMonoOn _), Fin.sort_univ,
        List.ofFn_eq_map]
    rw [hsort]
    exact ⟨fun h => h.2.2, fun h => ⟨τ.toFun_injective, τ.image_toFun ▸ τ.verts_mem, h⟩⟩
  refine (hsum x y).trans
    ((congrArg (· * _) (regionWeight_side (M := M) (fi := fi) hT ε hA2 hBo d.1)).trans ?_)
  refine (congrArg _ (sum_congr rfl fun c _ => congrArg₂ (· * ·) (congrArg₂ (· * ·)
      (congrArg Units.val ((prod_surfaceVertices_dualComplex c d.1 d.anchor_mem).trans
        (finprod_congr fun e => congrArg (ψ (c.1 e).1 ^ ·) (simplexWeight_sideEdge ε hBo e))))
      (prod_pointColours_dualComplex _ hP c Ed σ h4 hσ hz hEd))
      (show _ = (∏ᶠ q : EndFlag (A.ballComplex T ε) fo (A.seamComplex T ε),
          flagCoord n (y.1 q.1.1) (surfaceColours c q.1.2)) *
        ∏ᶠ q : EndIncidence (A.ballComplex T ε) fo (A.seamComplex T ε),
          edgeKernel S ψ φ q.1.2.1 q.1.2.2.1 (y.2 q.1.1) (lineColours c q.1.2.1) by
        simp only [finprod_of_isEmpty, one_mul]
        rfl))).trans
    (sum_colourings_side hψ hφ hS_ne hS_all hT _ rfl _ _ (surfaceKernel ψ φ s y) fun c c₀ hc => ?_)
  refine (endKernels_side ε hBo c c₀ hc y).trans ?_
  unfold surfaceKernel
  refine congrArg _ (finprod_congr fun q => if_congr (Eq.congr_left (hs _ ?_ ?_)) rfl rfl)
  · exact q.1.2.2.2.2
  · exact OrdTriangle.card_verts q.1.2

variable [TensorCat.IsSphericalFusion k C]

/-- **The two sides of a move have one state sum.** -/
theorem stateSum_move [IsAlgClosed k]
    (hS_ne : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hS_all : ∀ X : C, IsSimpleObject k X → ∃ i, Nonempty (X ≅ S i))
    (hA : _root_.IsSphericalOrbifoldDatum S hS A)
    (T : Finset (Fin 5)) (hT : T.Nonempty) (hT' : T ≠ univ) (ε : ℤˣ) :
    ∃ (E : DefectObj (_root_.trivialRTData k))
      (B B' : DefectBordism (DefectObj.empty (_root_.trivialRTData k)) E),
      E.complex = A.seamComplex T ε ∧
      B.complex = A.ballComplex T ε ∧ Set.EqOn B.outMap id E.complex.vertices ∧
      B'.complex = A.ballComplex Tᶜ (-ε) ∧ Set.EqOn B'.outMap id E.complex.vertices ∧
      ∀ (μ : ObjectMarking (DefectObj.empty (_root_.trivialRTData k)).complex)
        (ν : ObjectMarking E.complex) (d : Decoration B.complex B.inMap B.outMap μ ν)
        (d' : Decoration B'.complex B'.inMap B'.outMap μ ν), d.stateSumMap = d'.stateSumMap := by
  classical
  have hTc : Tᶜ.Nonempty := nonempty_iff_ne_empty.2 fun h => hT' (compl_eq_empty_iff T |>.1 h)
  obtain ⟨E, B, B', hE, hB, hBid, hB', hBid'⟩ :=
    OrbifoldLabels.exists_sideBordisms_of_lowerSpheres
      (IsSphericalOrbifoldDatum.hasLowerSpheres hA) hT hTc ε
  have hBo : Set.EqOn B.outMap id E.complex.vertices := fun _ _ => by rw [hBid]
  have hBo' : Set.EqOn B'.outMap id E.complex.vertices := fun _ _ => by rw [hBid']
  refine ⟨E, B, B', hE, hB, hBo, hB', hBo', fun μ ν d d' => ?_⟩
  obtain ⟨-, -, -, ψ, φ, hψ, hφ, hA2, hA1, hA0, hpos, hneg⟩ := hA
  have hdim : IsAdditiveSpherical.categoryDim k C ≠ 0 := fun h => by
    rw [h, mul_zero] at hφ
    exact zero_ne_one hφ
  have hL : simplexBoundarySeam 3 T = simplexBoundarySeam 3 Tᶜ := by
    refine PreAbstractSimplicialComplex.ext (Set.ext fun f => ?_)
    change _ ∧ _ ↔ _ ∧ _
    rw [compl_compl]
    exact and_comm
  refine LinearMap.ext fun g => funext fun y => ?_
  refine finsum_congr fun x => congrArg (· * g x) ?_
  have hMf : (DefectObj.empty (_root_.trivialRTData k)).complex.faces = ∅ := by
    ext t
    simp [DefectObj.empty, StratifiedComplex.mem_faces, StratifiedComplex.empty]
  have hd := Prebordism.isDecorated_toPrebordism B
  have hd' := Prebordism.isDecorated_toPrebordism B'
  rw [stateSum_side hψ hφ hA2 hA1 hA0 hpos hneg hS_ne hS_all hT ε hMf hE hB d
      hd.hasFacets B.injOn_in B.injOn_out B.label_in B.label_out B.disjoint_ends
      (hd.isContractedOnce d.1) hBo _ rfl (seamSign 3 T ε) (fun _ _ _ => rfl) x y,
    stateSum_side hψ hφ hA2 hA1 hA0 hpos hneg hS_ne hS_all hTc (-ε) hMf
      (hE.trans (OrbifoldLabels.seamComplex_compl_neg hT hTc).symm) hB' d'
      hd'.hasFacets B'.injOn_in B'.injOn_out B'.label_in B'.label_out B'.disjoint_ends
      (hd'.isContractedOnce d'.1) hBo' _ hL (seamSign 3 T ε)
      (fun f hf h3 => seamSign_compl ε hf h3) x y]
  exact sum_congr rfl fun c₀ _ => congrArg _ (sum_congr rfl fun c₁ _ =>
    relativeStateSum_simplexBoundaryBall S hS hS_ne hS_all hdim T hT hT' ε c₁ c₀)

end DefectTQFT

end
