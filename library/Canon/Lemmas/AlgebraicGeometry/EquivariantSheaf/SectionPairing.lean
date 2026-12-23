/-
Pairings of sections and the tensor product along the diagonal.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.DerivedTensor
import Canon.Lemmas.Algebra.Homology.TwoSidedBar.Pairing
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.BarOpen
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.ExternalProductExact
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.FreeCover
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.UnitExternal

/-!
# Pairings of sections and the tensor product along the diagonal

A bilinear pairing of the sums of weights of two modules with values in a third that commutes
with restriction and adds weights gives a map from the tensor product of the external product
with the bimodule of the diagonal.  It is an isomorphism if on every open the third is the tensor
product of the first two over the functions there.

## Main definitions and results

* `AlgebraicGeometry.GradedRingDiagram.SectionPairing`
* `AlgebraicGeometry.GradedRingDiagram.SectionPairing.map₂_comp_descTensor`
* `AlgebraicGeometry.GradedRingDiagram.SectionPairing.isIso_descTensor`
-/

open CategoryTheory CategoryTheory.Linear DirectSum TensorProduct LaurentCoaction LaurentPolynomial

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

open External RightModule

variable {P : Type} [Preorder P] {X : GradedRingDiagram P}

/-- A bilinear pairing of sums of weights that commutes with restriction and adds weights. -/
structure SectionPairing (M N L : X.Modules) where
  /-- The pairing on an open. -/
  bilin : ∀ U, Tot M U →ₗ[X.ring U] Tot N U →ₗ[X.ring U] Tot L U
  res : ∀ {U V : P} (h : U ≤ V) (x : Tot M U) (y : Tot N U),
    totRes L h (bilin U x y) = bilin V (totRes M h x) (totRes N h y)
  weight : ∀ (U : P) (i j : ℤ) (x : M.obj.obj (⟨U, i⟩ : X.Site))
    (y : N.obj.obj (⟨U, j⟩ : X.Site)),
    ∃ c, bilin U (totOf M U i x) (totOf N U j y) = totOf L U (i + j) c

namespace SectionPairing

variable {M N L : X.Modules} (β : SectionPairing M N L)

/-- The pairing on tensors of sections. -/
def mulPair (U : P) : PairTot M N (U, U) →ₗ[ℂ] Tot L U :=
  TensorProduct.lift ((β.bilin U).restrictScalars₁₂ ℂ ℂ)

theorem mulPair_tmul (U : P) (x : Tot M U) (y : Tot N U) :
    β.mulPair U (x ⊗ₜ[ℂ] y) = β.bilin U x y :=
  rfl

theorem mulPair_pairAct (U : P) (s : X.ring U ⊗[ℂ] X.ring U) (z : PairTot M N (U, U)) :
    β.mulPair U (pairAct M N (U, U) s z) = mulFunctions U s • β.mulPair U z := by
  induction s using TensorProduct.induction_on with
  | zero =>
    refine ((congrArg (β.mulPair U) (LinearMap.congr_fun
      (map_zero (pairAct M N (U, U))) z)).trans (map_zero _)).trans ?_
    exact ((congrArg (fun a : X.ring U => a • β.mulPair U z)
      (map_zero (mulFunctions (X := X) U))).trans (zero_smul _ _)).symm
  | add s s' hs hs' =>
    refine ((congrArg (β.mulPair U) (LinearMap.congr_fun
      (map_add (pairAct M N (U, U)) s s') z)).trans (map_add _ _ _)).trans ?_
    refine ((congrArg₂ (· + ·) hs hs').trans ?_)
    exact ((congrArg (fun a : X.ring U => a • β.mulPair U z)
      (map_add (mulFunctions (X := X) U) s s')).trans (add_smul _ _ _)).symm
  | tmul a b =>
    rw [pairAct_tmul, mulFunctions_tmul]
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z z' hz hz' => simp only [map_add, smul_add, hz, hz']
    | tmul x y =>
      rw [TensorProduct.map_tmul, mulPair_tmul, mulPair_tmul]
      show β.bilin U (a • x) (b • y) = _
      rw [map_smul (β.bilin U) a x, LinearMap.smul_apply, map_smul, smul_smul]

theorem totRes_mulPair {U V : P} (h : U ≤ V) (z : PairTot M N (U, U)) :
    totRes L h (β.mulPair U z) =
      β.mulPair V (pairRes M N (show ((U, U) : P × P) ≤ (V, V) from ⟨h, h⟩) z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | tmul x y =>
    rw [mulPair_tmul, pairRes_tmul, mulPair_tmul]
    exact β.res h x y

theorem pairRes_pairRes {U V W : P × P} (h : U ≤ V) (h' : V ≤ W) (z : PairTot M N U) :
    pairRes M N h' (pairRes M N h z) = pairRes M N (h.trans h') z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | tmul x y => simp only [pairRes_tmul, totRes_trans]

theorem pairRes_self (U : P × P) (z : PairTot M N U) : pairRes M N (le_refl U) z = z := by
  induction z using TensorProduct.induction_on with
  | zero => exact map_zero _
  | add z z' hz hz' => rw [map_add, hz, hz']
  | tmul x y =>
    rw [pairRes_tmul]
    exact congrArg₂ (· ⊗ₜ[ℂ] ·) (totRes_self x) (totRes_self y)

/-- A restricted tensor of weight `A.wt` pairs to an element of that weight. -/
theorem exists_mulPair_pairRes {A : (X.prod X).Site} {U : P} (h : A.pos ≤ (U, U))
    {z : PairTot M N A.pos} (hz : z ∈ External.weightPart M N A) :
    ∃ c, β.mulPair U (pairRes M N h z) = totOf L U A.wt c := by
  induction hz using Submodule.span_induction with
  | zero => exact ⟨0, by simp⟩
  | add z z' _ _ hz hz' =>
    obtain ⟨c, hc⟩ := hz
    obtain ⟨c', hc'⟩ := hz'
    exact ⟨c + c', by rw [map_add, map_add, hc, hc', map_add]⟩
  | smul r z _ hz =>
    obtain ⟨c, hc⟩ := hz
    exact ⟨r • c, by rw [map_smul, map_smul, hc, map_smul]⟩
  | mem z hz =>
    obtain ⟨i, j, x, y, hij, rfl⟩ := hz
    rw [pairRes_tmul, mulPair_tmul]
    have hx : totRes M h.1 (totOf M A.pos.1 i x) =
        totOf M U i (M.obj.map (homComponent h.1 i i 1) x) :=
      DirectSum.toModule_lof _ _ _
    have hy : totRes N h.2 (totOf N A.pos.2 j y) =
        totOf N U j (N.obj.map (homComponent h.2 j j 1) y) :=
      DirectSum.toModule_lof _ _ _
    obtain ⟨c, hc⟩ := β.weight U i j (M.obj.map (homComponent h.1 i i 1) x)
      (N.obj.map (homComponent h.2 j j 1) y)
    rw [hx, hy, hc, ← hij]
    exact ⟨c, rfl⟩

/-- A homogeneous multiple of a pairing of homogeneous sections is its component. -/
theorem smul_mulPair_pairRes {A : (X.prod X).Site} {U : P} (h : A.pos ≤ (U, U))
    {z : PairTot M N A.pos} (hz : z ∈ External.weightPart M N A) {f : X.ring U} {k : ℤ}
    (hf : f ∈ X.piece U (k - A.wt)) :
    f • β.mulPair U (pairRes M N h z) =
      totOf L U k ((f • β.mulPair U (pairRes M N h z)) k) := by
  obtain ⟨c, hc⟩ := β.exists_mulPair_pairRes h hz
  rw [hc, smul_totOf (i := k - A.wt) (e := k) (by ring) hf, DirectSum.lof_apply]

open scoped Classical in
/-- The value of the pairing at an open and a weight. -/
def pairValue (A : (X.prod X).Site) (B : X.Site) :
    (((externalProduct X X).obj M).obj N).obj.obj A →ₗ[ℂ]
      (Map.diagonal X).homTo A B →ₗ[ℂ] L.obj.obj B :=
  if h : A.pos ≤ (B.pos, B.pos) then
    LinearMap.mk₂ ℂ (fun (z : External.weightPart M N A) (y : (Map.diagonal X).homTo A B) =>
        (y.1 • β.mulPair B.pos (pairRes M N h z.1)) B.wt)
      (fun z z' y => by
        show (y.1 • β.mulPair B.pos (pairRes M N h (z.1 + z'.1))) B.wt = _
        rw [map_add, map_add, smul_add]
        rfl)
      (fun c z y => by
        show (y.1 • β.mulPair B.pos (pairRes M N h (c • z.1))) B.wt = _
        rw [map_smul, map_smul, smul_comm]
        rfl)
      (fun z y y' => by
        show ((y.1 + y'.1) • _ : Tot L B.pos) B.wt = _
        rw [add_smul]
        rfl)
      fun c z y => by
        show ((c • y.1) • _ : Tot L B.pos) B.wt = _
        rw [smul_assoc]
        rfl
  else 0

theorem pairValue_of_le {A : (X.prod X).Site} {B : X.Site} (h : A.pos ≤ (B.pos, B.pos))
    (z : External.weightPart M N A) (y : (Map.diagonal X).homTo A B) :
    β.pairValue A B z y = (y.1 • β.mulPair B.pos (pairRes M N h z.1)) B.wt := by
  rw [pairValue, dif_pos h]
  rfl

theorem pairValue_of_not_le {A : (X.prod X).Site} {B : X.Site} (h : ¬A.pos ≤ (B.pos, B.pos)) :
    β.pairValue A B = 0 :=
  dif_neg h

/-- The values commute with morphisms of the source. -/
theorem pairValue_map (A : (X.prod X).Site) {B B' : X.Site} (g : B ⟶ B')
    (z : (((externalProduct X X).obj M).obj N).obj.obj A)
    (y : ((Map.diagonal X).bimodule.obj (Opposite.op A)).obj.obj B) :
    β.pairValue A B' z (((Map.diagonal X).bimodule.obj (Opposite.op A)).obj.map g y) =
      L.obj.map g (β.pairValue A B z y) := by
  change (Map.diagonal X).homTo A B at y
  change External.weightPart M N A at z
  by_cases hA : A.pos ≤ (B.pos, B.pos)
  swap
  · obtain rfl : y = 0 := Subtype.ext (y.2.2 hA)
    show β.pairValue A B' z ((((Map.diagonal X).bimoduleObj A).obj.map g).hom 0) =
      L.obj.map g (β.pairValue A B z 0)
    exact ((congrArg (β.pairValue A B' z) (map_zero _)).trans (map_zero _)).trans
      ((congrArg _ (map_zero (β.pairValue A B z))).trans (map_zero _)).symm
  by_cases hB : B.pos ≤ B'.pos
  swap
  · obtain rfl : g = 0 := Subtype.ext (g.2.2 hB)
    rw [Functor.map_zero, Functor.map_zero]
    exact map_zero (β.pairValue A B' z)
  have hA' : A.pos ≤ (B'.pos, B'.pos) := hA.trans ⟨hB, hB⟩
  show β.pairValue A B' z ⟨Map.resMul g y.1, _⟩ = L.obj.map g (β.pairValue A B z y)
  rw [β.pairValue_of_le hA', β.pairValue_of_le hA]
  have hm : β.mulPair B'.pos (pairRes M N hA' z.1) =
      totRes L hB (β.mulPair B.pos (pairRes M N hA z.1)) := by
    rw [β.totRes_mulPair hB, pairRes_pairRes]
  have key : (Map.resMul g y.1) • β.mulPair B'.pos (pairRes M N hA' z.1) =
      totOf L B'.pos B'.wt
        (L.obj.map g ((y.1 • β.mulPair B.pos (pairRes M N hA z.1)) B.wt)) := by
    have h₁ : X.res hB y.1 • totRes L hB (β.mulPair B.pos (pairRes M N hA z.1)) =
        totRes L hB (y.1 • β.mulPair B.pos (pairRes M N hA z.1)) :=
      ((totRes L hB).map_smulₛₗ y.1 _).symm
    rw [Map.resMul_apply g hB, mul_comm, mul_smul, hm, h₁,
      β.smul_mulPair_pairRes hA z.2 y.2.1, DirectSum.lof_apply]
    exact smul_totRes_totOf (M := L) hB g _
  show (Map.resMul g y.1 • β.mulPair B'.pos (pairRes M N hA' z.1)) B'.wt = _
  rw [key, DirectSum.lof_apply]

/-- The values are balanced over the morphisms of the target. -/
theorem pairValue_balanced {A' A : (X.prod X).Site} (f : A' ⟶ A) (B : X.Site)
    (z : (((externalProduct X X).obj M).obj N).obj.obj A')
    (y : ((Map.diagonal X).bimodule.obj (Opposite.op A)).obj.obj B) :
    β.pairValue A B ((((externalProduct X X).obj M).obj N).obj.map f z) y =
      β.pairValue A' B z (((Map.diagonal X).bimodule.map f.op).hom.app B y) := by
  change (Map.diagonal X).homTo A B at y
  change External.weightPart M N A' at z
  by_cases hA : A.pos ≤ (B.pos, B.pos)
  swap
  · obtain rfl : y = 0 := Subtype.ext (y.2.2 hA)
    exact (map_zero _).trans ((congrArg _ (map_zero _)).trans (map_zero _)).symm
  by_cases h : A'.pos ≤ A.pos
  swap
  · obtain rfl : f = 0 := Subtype.ext (f.2.2 h)
    rw [Functor.map_zero]
    refine (LinearMap.congr_fun (map_zero (β.pairValue A B)) y).trans (Eq.symm ?_)
    refine (congrArg (β.pairValue A' B z) (Subtype.ext ?_)).trans (map_zero _)
    show (Map.diagonal X).pullFun (0 : A' ⟶ A) B.pos * y.1 = 0
    rw [(Map.diagonal X).pullFun_of_le _ hA]
    show (Map.diagonal X).app _ ((X.prod X).res hA 0) * y.1 = 0
    exact (congrArg (· * y.1) ((congrArg _ (map_zero _)).trans (map_zero _))).trans (zero_mul _)
  have hA' : A'.pos ≤ (B.pos, B.pos) := h.trans hA
  let s : X.ring B.pos ⊗[ℂ] X.ring B.pos := (X.prod X).res hA f.1
  have hf : (Map.diagonal X).pullFun f B.pos = mulFunctions B.pos s :=
    (Map.diagonal X).pullFun_of_le f hA
  have hm : β.mulPair B.pos (pairRes M N hA (pairMap M N f z.1)) =
      mulFunctions B.pos s • β.mulPair B.pos (pairRes M N hA' z.1) :=
    (congrArg (β.mulPair B.pos) ((congrArg (pairRes M N hA) (pairMap_of_le M N f h z.1)).trans
      (pairRes_pairAct M N hA f.1 _))).trans ((β.mulPair_pairAct B.pos s _).trans
        (congrArg (fun w => mulFunctions B.pos s • β.mulPair B.pos w)
          (pairRes_pairRes h hA z.1)))
  refine (β.pairValue_of_le hA _ y).trans (Eq.trans ?_ (β.pairValue_of_le hA' z _).symm)
  refine congrArg (fun w : Tot L B.pos => w B.wt) ?_
  show y.1 • β.mulPair B.pos (pairRes M N hA (pairMap M N f z.1)) =
    ((Map.diagonal X).pullFun f B.pos * y.1) • β.mulPair B.pos (pairRes M N hA' z.1)
  rw [hf, hm, smul_smul, mul_comm]

/-- **The pairing with the bimodule of the diagonal.** -/
def toPairing :
    Pairing (Map.diagonal X).bimodule (((externalProduct X X).obj M).obj N) L where
  app := β.pairValue
  naturality := β.pairValue_map
  balanced := β.pairValue_balanced

/-- The maps out of the tensor product with the bimodule of the diagonal are natural. -/
theorem map₂_comp_descTensor {M' N' L' : X.Modules} (β' : SectionPairing M' N' L')
    {φ : M ⟶ M'} {ψ : N ⟶ N'} (χ : L ⟶ L')
    (h : ∀ U x y, β'.bilin U (totMap U φ x) (totMap U ψ y) = totMap U χ (β.bilin U x y))
    {f : ((externalProduct X X).obj M).obj N ⟶ ((externalProduct X X).obj M').obj N'}
    (hf : f = External.map φ ψ) :
    (tensorWith (Map.diagonal X).bimodule).map f ≫ β'.toPairing.descTensor =
      β.toPairing.descTensor ≫ χ :=
  β.toPairing.map_comp_descTensor β'.toPairing f χ fun A B z y => by
    change External.weightPart M N A at z
    change (Map.diagonal X).homTo A B at y
    show β'.pairValue A B (f.hom.app A z) y = χ.hom.app B (β.pairValue A B z y)
    by_cases hA : A.pos ≤ (B.pos, B.pos)
    swap
    · rw [β.pairValue_of_not_le hA, β'.pairValue_of_not_le hA]
      exact (map_zero _).symm
    rw [β.pairValue_of_le hA, hf]
    refine (β'.pairValue_of_le hA _ y).trans ?_
    show (y.1 • β'.mulPair B.pos (External.pairRes M' N' hA
      (External.pairTotMap φ ψ A.pos z.1))) B.wt = _
    have key : β'.mulPair B.pos (External.pairRes M' N' hA
        (External.pairTotMap φ ψ A.pos z.1)) =
        totMap B.pos χ (β.mulPair B.pos (External.pairRes M N hA z.1)) := by
      generalize z.1 = w
      induction w using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add w w' hw hw' => simp only [map_add, hw, hw']
      | tmul x x' =>
        rw [External.pairTotMap, TensorProduct.map_tmul, External.pairRes_tmul,
          External.pairRes_tmul, mulPair_tmul, mulPair_tmul, ← h]
        exact congrArg₂ (fun v v' => β'.bilin B.pos v v') (totRes_totMap hA.1 φ x).symm
          (totRes_totMap hA.2 ψ x').symm
    rw [key, ← map_smul]
    exact totMapLin_apply χ _ B.wt

/-- The unit, a function of weight zero from the square of an open to it. -/
abbrev oneAt (U : P) (k : ℤ) :
    (Map.diagonal X).homTo (⟨(U, U), k⟩ : (X.prod X).Site) (⟨U, k⟩ : X.Site) :=
  BarOpen.one (Map.diagonal X) U k

/-- A tensor of sections on a square, in the tensor product with the bimodule. -/
def squareGen (U : P) (k : ℤ) : PairTot M N (U, U) →ₗ[ℂ]
    ((bimoduleSum (Map.diagonal X).bimodule).obj
      (((externalProduct X X).obj M).obj N)).obj.obj (⟨U, k⟩ : X.Site) :=
  incl (fun A => (Map.diagonal X).bimodule.obj (Opposite.op A)) _
      (⟨(U, U), k⟩ : (X.prod X).Site) (⟨U, k⟩ : X.Site) ∘ₗ
    (TensorProduct.mk ℂ _ _).flip (oneAt U k) ∘ₗ
      (weightProj M N (U, U) k).codRestrict
        (External.weightPart M N (⟨(U, U), k⟩ : (X.prod X).Site))
        fun z => weightProj_mem M N (⟨(U, U), k⟩ : (X.prod X).Site) z

/-- Its class. -/
def squareClass (U : P) (k : ℤ) : PairTot M N (U, U) →ₗ[ℂ]
    ((tensorWith (Map.diagonal X).bimodule).obj
      (((externalProduct X X).obj M).obj N)).obj.obj (⟨U, k⟩ : X.Site) :=
  (((tensorProj (Map.diagonal X).bimodule).app _).hom.app (⟨U, k⟩ : X.Site)).hom ∘ₗ
    squareGen U k

/-- The class of a tensor of weight `k`. -/
theorem squareClass_of_mem {U : P} {k : ℤ} {z : PairTot M N (U, U)}
    (hz : z ∈ External.weightPart M N (⟨(U, U), k⟩ : (X.prod X).Site)) :
    squareClass U k z =
      ((tensorProj (Map.diagonal X).bimodule).app _).hom.app (⟨U, k⟩ : X.Site)
        (incl (fun A => (Map.diagonal X).bimodule.obj (Opposite.op A))
          (((externalProduct X X).obj M).obj N) (⟨(U, U), k⟩ : (X.prod X).Site) _
          ((⟨z, hz⟩ : External.weightPart M N (⟨(U, U), k⟩ : (X.prod X).Site)) ⊗ₜ oneAt U k)) :=
  congrArg (fun w : External.weightPart M N (⟨(U, U), k⟩ : (X.prod X).Site) =>
    ((tensorProj (Map.diagonal X).bimodule).app _).hom.app (⟨U, k⟩ : X.Site)
      (incl (fun A => (Map.diagonal X).bimodule.obj (Opposite.op A))
        (((externalProduct X X).obj M).obj N) (⟨(U, U), k⟩ : (X.prod X).Site) _
        (w ⊗ₜ oneAt U k)))
    (Subtype.ext (weightProj_eq_self M N (A := (⟨(U, U), k⟩ : (X.prod X).Site)) hz))

/-- A morphism into a square moves to the bimodule. -/
theorem tensorProj_incl_map_square {U : P} {A : (X.prod X).Site} {k : ℤ}
    (g : A ⟶ (⟨(U, U), k⟩ : (X.prod X).Site)) (h : A.pos ≤ ((U, U) : P × P))
    (z : External.weightPart M N A) (y : (Map.diagonal X).homTo A (⟨U, k⟩ : X.Site))
    (hy : y.1 = (Map.diagonal X).app U g.1) :
    squareClass U k (pairAct M N (U, U) g.1 (pairRes M N h z.1)) =
      ((tensorProj (Map.diagonal X).bimodule).app _).hom.app (⟨U, k⟩ : X.Site)
        (incl (fun A => (Map.diagonal X).bimodule.obj (Opposite.op A))
          (((externalProduct X X).obj M).obj N) A _ (z ⊗ₜ y)) := by
  have e : pairMap M N g z.1 = pairAct M N (U, U) g.1 (pairRes M N h z.1) :=
    pairMap_of_le M N g h z.1
  have hm : pairAct M N (U, U) g.1 (pairRes M N h z.1) ∈
      External.weightPart M N (⟨(U, U), k⟩ : (X.prod X).Site) :=
    e ▸ pairMap_mem M N g z.2
  rw [squareClass_of_mem hm]
  refine (congrArg (fun w : External.weightPart M N (⟨(U, U), k⟩ : (X.prod X).Site) =>
    ((tensorProj (Map.diagonal X).bimodule).app _).hom.app (⟨U, k⟩ : X.Site)
      (incl (fun A => (Map.diagonal X).bimodule.obj (Opposite.op A))
        (((externalProduct X X).obj M).obj N) (⟨(U, U), k⟩ : (X.prod X).Site) _
        (w ⊗ₜ oneAt U k)))
    (show (⟨_, hm⟩ : External.weightPart M N (⟨(U, U), k⟩ : (X.prod X).Site)) =
      ⟨pairMap M N g z.1, pairMap_mem M N g z.2⟩ from Subtype.ext e.symm)).trans ?_
  refine (tensorProj_incl_map (Map.diagonal X).bimodule
    (((externalProduct X X).obj M).obj N) g _ z (oneAt U k)).trans ?_
  refine congrArg (fun w : (Map.diagonal X).homTo A (⟨U, k⟩ : X.Site) =>
    ((tensorProj (Map.diagonal X).bimodule).app _).hom.app (⟨U, k⟩ : X.Site)
      (incl (fun A => (Map.diagonal X).bimodule.obj (Opposite.op A))
        (((externalProduct X X).obj M).obj N) A _ (z ⊗ₜ w))) (Subtype.ext ?_)
  rw [hy]
  exact BarOpen.pullHom_coe (Map.diagonal X) U g

/-- The class is balanced over the functions on the open. -/
theorem squareClass_smul (U : P) (k : ℤ) (r : X.ring U) (x : Tot M U) (y : Tot N U) :
    squareClass U k ((r • x) ⊗ₜ[ℂ] y) = squareClass U k (x ⊗ₜ[ℂ] (r • y)) := by
  suffices h : ∀ z : PairTot M N (U, U),
      squareClass U k (pairAct M N (U, U) (r ⊗ₜ[ℂ] (1 : X.ring U)) z) =
        squareClass U k (pairAct M N (U, U) ((1 : X.ring U) ⊗ₜ[ℂ] r) z) by
    have h₀ := h (x ⊗ₜ[ℂ] y)
    rw [pairAct_tmul, pairAct_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul, act_one,
      act_one] at h₀
    exact h₀
  intro z
  induction z using pairTot_induction with
  | hadd z z' hz hz' => simp only [map_add, hz, hz']
  | htmul i j x y =>
    induction r using piece_induction with
    | hadd a b ha hb =>
      rw [TensorProduct.add_tmul, TensorProduct.tmul_add]
      simp only [map_add, LinearMap.add_apply, ha, hb]
    | hpiece d r hr =>
      let A : (X.prod X).Site := ⟨(U, U), i + j⟩
      let w : External.weightPart M N A :=
        ⟨totOf M U i x ⊗ₜ[ℂ] totOf N U j y, Submodule.subset_span ⟨i, j, x, y, rfl, rfl⟩⟩
      have hl : (show (X.prod X).ring (U, U) from r ⊗ₜ[ℂ] (1 : X.ring U)) ∈
          (X.prod X).piece (U, U) d := by
        refine (mem_piece _).2 ((prodCoaction_tmul hr (one_mem_piece U)).trans ?_)
        rw [add_zero]
        rfl
      have hr' : (show (X.prod X).ring (U, U) from (1 : X.ring U) ⊗ₜ[ℂ] r) ∈
          (X.prod X).piece (U, U) d := by
        refine (mem_piece _).2 ((prodCoaction_tmul (one_mem_piece U) hr).trans ?_)
        rw [zero_add]
        rfl
      by_cases hk : i + j + d = k
      · subst hk
        let g₁ : A ⟶ (⟨(U, U), i + j + d⟩ : (X.prod X).Site) :=
          Site.homMk (le_refl (U, U)) (show _ ∈ (X.prod X).piece (U, U) (i + j + d - (i + j)) by
            rw [add_sub_cancel_left]; exact hl)
        let g₂ : A ⟶ (⟨(U, U), i + j + d⟩ : (X.prod X).Site) :=
          Site.homMk (le_refl (U, U)) (show _ ∈ (X.prod X).piece (U, U) (i + j + d - (i + j)) by
            rw [add_sub_cancel_left]; exact hr')
        let v : (Map.diagonal X).homTo A (⟨U, i + j + d⟩ : X.Site) :=
          ⟨r, by rw [show (⟨U, i + j + d⟩ : X.Site).wt - A.wt = d from add_sub_cancel_left _ _]
                 exact hr, fun h => absurd (le_refl (U, U)) h⟩
        have e₁ := tensorProj_incl_map_square g₁ (le_refl (U, U)) w v
          (show r = mulFunctions U (r ⊗ₜ[ℂ] (1 : X.ring U)) by
            rw [mulFunctions_tmul, mul_one])
        have e₂ := tensorProj_incl_map_square g₂ (le_refl (U, U)) w v
          (show r = mulFunctions U ((1 : X.ring U) ⊗ₜ[ℂ] r) by
            rw [mulFunctions_tmul, one_mul])
        rw [pairRes_self] at e₁ e₂
        exact e₁.trans e₂.symm
      · have key (s : (X.prod X).ring (U, U)) (hs : s ∈ (X.prod X).piece (U, U) d) :
            squareClass U k (pairAct M N (U, U) s w.1) = 0 := by
          have hmem := pairMap_mem M N (A := A) (B := (⟨(U, U), i + j + d⟩ : (X.prod X).Site))
            (Site.homMk (le_refl (U, U)) (show s ∈ (X.prod X).piece (U, U) (i + j + d - (i + j)) by
              rw [add_sub_cancel_left]; exact hs)) w.2
          rw [pairMap_of_le M N _ (le_refl (U, U)), pairRes_self] at hmem
          have h0 : weightProj M N (U, U) k (pairAct M N (U, U) s w.1) = 0 := by
            suffices h : ∀ t ∈ External.weightPart M N (⟨(U, U), i + j + d⟩ : (X.prod X).Site),
                weightProj M N (U, U) k t = 0 from h _ hmem
            intro t ht
            induction ht using Submodule.span_induction with
            | zero => exact map_zero _
            | add t t' _ _ ht ht' => rw [map_add, ht, ht', add_zero]
            | smul c t _ ht => rw [map_smul, ht, smul_zero]
            | mem t ht =>
              obtain ⟨a, b, x, y, hab, rfl⟩ := ht
              change a + b = i + j + d at hab
              rw [weightProj_totOf, if_neg (by omega)]
          let S : (X.prod X).Site := ⟨(U, U), k⟩
          let c := (weightProj M N (U, U) k).codRestrict (External.weightPart M N S)
            (fun z => weightProj_mem M N S z) (pairAct M N (U, U) s w.1)
          let G := (((tensorProj (Map.diagonal X).bimodule).app
              (((externalProduct X X).obj M).obj N)).hom.app (⟨U, k⟩ : X.Site)).hom ∘ₗ
            incl (fun A => (Map.diagonal X).bimodule.obj (Opposite.op A)) _ S (⟨U, k⟩ : X.Site) ∘ₗ
              (TensorProduct.mk ℂ _ _).flip (oneAt U k)
          show G c = 0
          exact (congrArg G (Subtype.ext h0 : c = 0)).trans (map_zero G)
        exact (key _ hl).trans (key _ hr').symm

/-- The class depends only on the tensor over the functions on the open. -/
theorem squareClass_eq_of_mulPair_eq
    (hinj : ∀ U, Function.Injective (TensorProduct.lift (β.bilin U)))
    {U : P} {k : ℤ} {w w' : PairTot M N (U, U)} (h : β.mulPair U w = β.mulPair U w') :
    squareClass U k w = squareClass U k w' := by
  let q : PairTot M N (U, U) →ₗ[ℂ] Tot M U ⊗[X.ring U] Tot N U :=
    TensorProduct.lift ((TensorProduct.mk (X.ring U) (Tot M U) (Tot N U)).restrictScalars₁₂ ℂ ℂ)
  let G := squareClass (M := M) (N := N) U k
  let G' : Tot M U ⊗[X.ring U] Tot N U →+
      ((tensorWith (Map.diagonal X).bimodule).obj
        (((externalProduct X X).obj M).obj N)).obj.obj (⟨U, k⟩ : X.Site) :=
    TensorProduct.liftAddHom
      (AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y => G (x ⊗ₜ[ℂ] y))
          fun y y' => (congrArg G (TensorProduct.tmul_add x y y')).trans (map_add G _ _))
        fun x x' => AddMonoidHom.ext fun y =>
          (congrArg G (TensorProduct.add_tmul x x' y)).trans (map_add G _ _))
      fun r x y => squareClass_smul U k r x y
  have hG (z : PairTot M N (U, U)) : G' (q z) = G z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z z' hz hz' => simp only [map_add, hz, hz']
    | tmul x y => rfl
  have hq (z : PairTot M N (U, U)) : TensorProduct.lift (β.bilin U) (q z) = β.mulPair U z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z z' hz hz' => simp only [map_add, hz, hz']
    | tmul x y => rfl
  show G w = G w'
  rw [← hG, ← hG, hinj U ((hq w).trans (h.trans (hq w').symm))]

/-- Pairing commutes with taking the part of a weight. -/
theorem mulPair_weightProj (U : P) (k : ℤ) (z : PairTot M N (U, U)) :
    β.mulPair U (weightProj M N (U, U) k z) = totOf L U k (β.mulPair U z k) := by
  induction z using pairTot_induction with
  | hadd z z' hz hz' =>
    rw [map_add, map_add, hz, hz', map_add, DirectSum.add_apply, map_add]
  | htmul i j x y =>
    rw [weightProj_totOf]
    obtain ⟨c, hc⟩ := β.weight U i j x y
    rw [β.mulPair_tmul, hc]
    split_ifs with h
    · subst h
      rw [DirectSum.lof_apply, β.mulPair_tmul, hc]
    · rw [map_zero]
      refine ((congrArg (totOf L U k) ?_).trans (map_zero _)).symm
      exact DirectSum.of_eq_of_ne (β := fun d : ℤ => L.obj.obj (⟨U, d⟩ : X.Site)) _ _ _ (Ne.symm h)

/-- **A pairing that is the tensor product on every open is the tensor product with the bimodule
of the diagonal.** -/
theorem isIso_descTensor (hbij : ∀ U, Function.Bijective (TensorProduct.lift (β.bilin U))) :
    IsIso β.toPairing.descTensor := by
  have hsurj (U : P) : LinearMap.range (β.mulPair U) = ⊤ :=
    LinearMap.range_eq_top.2 fun p => by
      obtain ⟨t, rfl⟩ := (hbij U).2 p
      induction t using TensorProduct.induction_on with
      | zero => exact ⟨0, by simp⟩
      | add t t' ht ht' =>
        obtain ⟨z, hz⟩ := ht
        obtain ⟨z', hz'⟩ := ht'
        exact ⟨z + z', by rw [map_add, map_add, hz, hz']⟩
      | tmul x y => exact ⟨x ⊗ₜ[ℂ] y, rfl⟩
  choose σ hσ using fun U => LinearMap.exists_rightInverse_of_surjective (β.mulPair U) (hsurj U)
  have hσ' (U : P) (p : Tot L U) : β.mulPair U (σ U p) = p := LinearMap.congr_fun (hσ U) p
  refine β.toPairing.isIso_descTensor
    (fun B => squareGen B.pos B.wt ∘ₗ σ B.pos ∘ₗ totOf L B.pos B.wt) (fun B c => ?_)
    fun A B z y => ?_
  · refine (β.toPairing.desc_app_incl _ _ _ _).trans ?_
    show β.pairValue (⟨(B.pos, B.pos), B.wt⟩ : (X.prod X).Site) B _ (oneAt B.pos B.wt) = c
    refine (β.pairValue_of_le (A := (⟨(B.pos, B.pos), B.wt⟩ : (X.prod X).Site)) (le_refl _) _ _).trans ?_
    show ((1 : X.ring B.pos) • β.mulPair B.pos (pairRes M N (le_refl ((B.pos, B.pos) : P × P))
      (weightProj M N (B.pos, B.pos) B.wt (σ B.pos (totOf L B.pos B.wt c))))) B.wt = c
    rw [one_smul, pairRes_self, β.mulPair_weightProj, hσ', DirectSum.lof_apply,
      DirectSum.lof_apply]
  · change External.weightPart M N A at z
    change (Map.diagonal X).homTo A B at y
    by_cases h : A.pos ≤ ((B.pos, B.pos) : P × P)
    swap
    · obtain rfl : y = 0 := Subtype.ext (y.2.2 h)
      show ((tensorProj (Map.diagonal X).bimodule).app _).hom.app B
        (incl (fun A => (Map.diagonal X).bimodule.obj (Opposite.op A))
          (((externalProduct X X).obj M).obj N) A B (z ⊗ₜ (0 : (Map.diagonal X).homTo A B))) = _
      rw [show β.toPairing.app A B z (0 : (Map.diagonal X).homTo A B) = 0 from map_zero _]
      simp only [map_zero]
      exact ((((tensorProj (Map.diagonal X).bimodule).app _).hom.app B).hom ∘ₗ
        incl (fun A => (Map.diagonal X).bimodule.obj (Opposite.op A))
          (((externalProduct X X).obj M).obj N) A B ∘ₗ
        TensorProduct.mk ℂ _ ((Map.diagonal X).homTo A B) z).map_zero
    let U := B.pos
    have hy : (show (X.prod X).ring (U, U) from (1 : X.ring U) ⊗ₜ[ℂ] y.1) ∈
        (X.prod X).piece (U, U) (B.wt - A.wt) := by
      refine (mem_piece _).2 ((prodCoaction_tmul (one_mem_piece U) y.2.1).trans ?_)
      rw [zero_add]
      rfl
    let g : A ⟶ (⟨(U, U), B.wt⟩ : (X.prod X).Site) := Site.homMk h hy
    have e := tensorProj_incl_map_square g h z y
      (show y.1 = mulFunctions U ((1 : X.ring U) ⊗ₜ[ℂ] y.1) by
        rw [mulFunctions_tmul, one_mul])
    refine e.symm.trans ?_
    refine β.squareClass_eq_of_mulPair_eq (fun U => (hbij U).1) ?_
    refine ((β.mulPair_pairAct U g.1 _).trans ?_).trans (hσ' U _).symm
    show mulFunctions U ((1 : X.ring U) ⊗ₜ[ℂ] y.1) • _ =
      totOf L U B.wt (β.pairValue A B z y)
    rw [mulFunctions_tmul, one_mul, β.pairValue_of_le h]
    exact β.smul_mulPair_pairRes h z.2 y.2.1

end SectionPairing

end AlgebraicGeometry.GradedRingDiagram

end
