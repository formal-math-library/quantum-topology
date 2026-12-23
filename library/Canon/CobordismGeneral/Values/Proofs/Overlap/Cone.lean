import Canon.CobordismGeneral.Slices.Proofs.Evaluation
import Canon.CobordismGeneral.Slices.Proofs.Point
import Canon.CobordismGeneral.Slices.Proofs.TruncationDuals
import Canon.CobordismGeneral.Values.Proofs.Hemispheres.Evaluation
import Canon.CobordismGeneral.Values.Proofs.Overlap.Band

/-!
# The tilted products over a convex set off a hyperplane

Over a convex set of last times off a coordinate hyperplane both sides of the tilted product are
framed bordisms, of dimensions `k` and `k + 1`, and the point goes to the point with a sheared
frame.  So when framed theories in both dimensions are objects, a target with duals sees the
tilted products over such a set as an equivalence.

## Main definitions

* `CobordismGeneral.Values.shear γ c`: the change of frames by a triangular matrix.

## Main results

* `CobordismGeneral.Values.isWeakEquivalence_precomp_framesPoint`: evaluation at the framed point.
* `CobordismGeneral.Values.isWeakEquivalence_precomp_bandPart_of_convex`: the equivalence.
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism HigherCat HigherBord
open CobordismLow (objectIndex)
open CobordismLow.Opens (fieldBord valueSub value fieldBordMap)
open CobordismLow.Slices (elementMap)
open Canon (mapSpace)

noncomputable section

namespace CobordismGeneral.Values

open Slices (LastTimes slicedType)

/-- **Evaluation at the framed point.** When framed field theories in a target are objects, maps
out of the bordisms with a frame are determined by their value at the point. -/
theorem isWeakEquivalence_precomp_framesPoint {m : ℕ}
    (D : SegalGamma ⥤ NUpleSimplicialSpace.{0} m) (hD : IsSymmetricMonoidalComplete D)
    (heval : HigherCat.IsWeakEquivalence (PBordFrGamma.evalPoint m D)) :
    Canon.IsWeakEquivalence
      (mapSpace.precomp (elementMap (Assembly.framesPoint m)) (CobordismLow.Local.model D)) := by
  obtain ⟨E, hE, hEeval⟩ := Assembly.exists_coreToFieldBord D hD
  exact (Slices.isWeakEquivalence_coherentNat_precomp_iff _ D).1
    ((Slices.isWeakEquivalence_evalAt_iff_precomp _).1
      (hE.of_comp_left (heval.of_homotopyClass_eq hEeval)))

section Shear

variable {n : ℕ}

/-- A multiple of the last vector added to each of the others, the last one being rescaled. -/
def shearVector (γ : Fin n → ℝ) (c : ℝ) (w : Fin (n + 1) → Ambient (n + 1)) :
    Fin (n + 1) → Ambient (n + 1) :=
  Fin.snoc (fun i ↦ w i.castSucc + γ i • w (Fin.last n)) (c • w (Fin.last n))

/-- The rows of the shear but the last. -/
theorem shearVector_castSucc (γ : Fin n → ℝ) (c : ℝ) (w : Fin (n + 1) → Ambient (n + 1))
    (i : Fin n) : shearVector γ c w i.castSucc = w i.castSucc + γ i • w (Fin.last n) :=
  Fin.snoc_castSucc (α := fun _ ↦ Ambient (n + 1)) _ _ i

/-- The last row of the shear. -/
theorem shearVector_last (γ : Fin n → ℝ) (c : ℝ) (w : Fin (n + 1) → Ambient (n + 1)) :
    shearVector γ c w (Fin.last n) = c • w (Fin.last n) :=
  Fin.snoc_last (α := fun _ ↦ Ambient (n + 1)) _ _

/-- The shear as a map of values. -/
def shearValue (γ : Fin n → ℝ) (c : ℝ) :
    C((frameType (n + 1) (n + 1)).Value, (frameType (n + 1) (n + 1)).Value) :=
  ⟨shearVector γ c, by
    change Continuous fun w : Fin (n + 1) → Ambient (n + 1) ↦ shearVector γ c w
    exact Continuous.finSnoc
      (continuous_pi fun i ↦ (continuous_apply _).add ((continuous_apply _).const_smul (γ i)))
      ((continuous_apply _).const_smul c)⟩

/-- Sheared frames are frames. -/
theorem isAdmissible_shearValue (γ : Fin n → ℝ) {c : ℝ} (hc : c ≠ 0)
    (W : Submodule ℝ (Ambient (n + 1))) (w : Fin (n + 1) → Ambient (n + 1))
    (hw : (frameType (n + 1) (n + 1)).IsAdmissible W w) :
    (frameType (n + 1) (n + 1)).IsAdmissible W (shearValue γ c w) := by
  change LinearIndependent ℝ (shearVector γ c w) ∧ ∀ i, shearVector γ c w i ∈ W
  refine ⟨Fintype.linearIndependent_iff.2 fun d hd ↦ ?_, fun i ↦ ?_⟩
  · have h : ∑ i, (Fin.snoc (fun i ↦ d i.castSucc)
        (∑ i, d i.castSucc * γ i + d (Fin.last n) * c) : Fin (n + 1) → ℝ) i • w i = 0 := by
      rw [← hd, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [shearVector_castSucc, shearVector_last, Fin.snoc_castSucc, Fin.snoc_last, smul_add,
        Finset.sum_add_distrib, add_smul, Finset.sum_smul, smul_smul, add_assoc]
    have h' := Fintype.linearIndependent_iff.1 hw.1 _ h
    have h₁ : ∀ i : Fin n, d i.castSucc = 0 := fun i ↦ by simpa using h' i.castSucc
    intro i
    induction i using Fin.lastCases with
    | cast i => exact h₁ i
    | last => simpa [h₁, hc] using h' (Fin.last n)
  · induction i using Fin.lastCases with
    | cast i =>
      rw [shearVector_castSucc]
      exact W.add_mem (hw.2 _) (W.smul_mem _ (hw.2 _))
    | last =>
      rw [shearVector_last]
      exact W.smul_mem _ (hw.2 _)

/-- The change of framed bordisms by a shear. -/
def shear (γ : Fin n → ℝ) (c : ℝ) (hc : c ≠ 0) :
    fieldBord (frameType (n + 1) (n + 1)) ⟶ fieldBord (frameType (n + 1) (n + 1)) :=
  fieldBordMap (shearValue γ c) (isAdmissible_shearValue γ hc)

/-- Shears undo each other. -/
theorem shear_comp_shear (γ γ' : Fin n → ℝ) (c c' : ℝ) (hc : c ≠ 0) (hc' : c' ≠ 0)
    (hcc : c' * c = 1) (hγ : ∀ i, γ i + γ' i * c = 0) :
    shear γ c hc ≫ shear γ' c' hc' = 𝟙 _ := by
  ext d L τ
  refine StructuredFamily.eq_of_value_eq ?_ fun p hp hp' ↦ ?_
  · rfl
  let w : Fin (n + 1) → Ambient (n + 1) := τ.2.value ⟨p, hp'⟩
  change shearVector γ' c' (shearVector γ c w) = w
  funext i
  induction i using Fin.lastCases with
  | cast i =>
    rw [shearVector_castSucc, shearVector_castSucc, shearVector_last, smul_smul, add_assoc,
      ← add_smul, hγ, zero_smul, add_zero]
  | last => rw [shearVector_last, shearVector_last, smul_smul, hcc, one_smul]

/-- A shear is invertible. -/
theorem isIso_shear (γ : Fin n → ℝ) (c : ℝ) (hc : c ≠ 0) : IsIso (shear γ c hc) :=
  ⟨shear (fun i ↦ -γ i * c⁻¹) c⁻¹ (inv_ne_zero hc),
    shear_comp_shear _ _ _ _ _ _ (inv_mul_cancel₀ hc) fun i ↦ by
      rw [mul_assoc, inv_mul_cancel₀ hc, mul_one, add_neg_cancel],
    shear_comp_shear _ _ _ _ _ _ (mul_inv_cancel₀ hc) fun i ↦ by ring⟩

end Shear

variable {k : ℕ} (ε : ℝ) (h : ε ≠ 0)

variable (a : Fin (k + 1)) (C : Set (Fin (k + 1) → ℝ)) (hCa : ∀ b ∈ C, b a ≠ 0)

/-- Framed bordisms as sliced bordisms over a set. -/
def fromFrames (b₀ : LastTimes k) (hb₀C : b₀.1 ∈ C) :
    fieldBord (frameType k k) ⟶ (timesOver k C).toDiagram :=
  CobordismLow.Local.Sub.lift (𝟙 _) (allFrames k) (fun _ _ ↦ trivial) ≫
    graphMap a C b₀ (hCa _ hb₀C) hb₀C

/-- Sliced bordisms over a set as framed bordisms. -/
def toFrames : (timesOver k C).toDiagram ⟶ fieldBord (frameType k k) :=
  dropMap a C hCa ≫ (allFrames k).ι

include hCa in
/-- Over a convex set the framed bordisms include locally. -/
theorem isLocal_fromFrames (hconv : Convex ℝ C) (b₀ : LastTimes k) (hb₀C : b₀.1 ∈ C) :
    CobordismLow.Local.IsLocal (fromFrames a C hCa b₀ hb₀C) := by
  have : IsIso (CobordismLow.Local.Sub.lift (𝟙 (fieldBord (frameType k k))) (allFrames k)
      (fun _ _ ↦ trivial)) := ⟨(allFrames k).ι, rfl, rfl⟩
  exact (CobordismLow.Local.isLocal_of_isIso _).comp
    (CobordismLow.Local.isLocal_of_levelwise
      (isWeakEquivalence_graphMap_app a C hCa hconv b₀ hb₀C))

include hCa in
/-- Over a convex set the sliced bordisms are seen as the framed ones. -/
theorem isWeakEquivalence_precomp_toFrames (hconv : Convex ℝ C) (b₀ : LastTimes k)
    (hb₀C : b₀.1 ∈ C) {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} k}
    (hD : IsSymmetricMonoidalComplete D) :
    Canon.IsWeakEquivalence
      (mapSpace.precomp (toFrames a C hCa) (CobordismLow.Local.model D)) := by
  have e : fromFrames a C hCa b₀ hb₀C ≫ toFrames a C hCa = 𝟙 _ := by
    rw [fromFrames, toFrames, Category.assoc, ← Category.assoc (graphMap a C b₀ _ hb₀C),
      graphMap_dropMap, Category.id_comp]
    rfl
  refine (Canon.IsWeakEquivalence.comp_iff_left
    ((isLocal_fromFrames a C hCa hconv b₀ hb₀C).isWeakEquivalence
      (CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hD))).1 ?_
  rw [← Canon.mapSpace.precomp_comp, e]
  exact (CobordismLow.Local.isLocal_of_isIso _).isWeakEquivalence
    (CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hD)

/-- The tilted product of the point with fixed last times, read as a frame, is a sheared point. -/
theorem app_framesPoint (b₀ : LastTimes k) (hb₀C : b₀.1 ∈ C) (hc : -ε⁻¹ * (b₀.1 ⬝ᵥ b₀.1) ≠ 0) :
    (((Functor.whiskerLeft (Slices.forgetLast k) (fromFrames a C hCa b₀ hb₀C) ≫
        bandPart ε h C ≫
          toFrames a.castSucc (bandSet C) (castSucc_ne_zero_of_mem_bandSet hCa)).app
      (objectIndex (k + 1))).app (op ⦋0⦌) (Assembly.framesPoint k)) =
    ((shear (fun i ↦ b₀.1 (a.succAbove i)) _ hc).app (objectIndex (k + 1))).app (op ⦋0⦌)
      (Assembly.framesPoint (k + 1)) := by
  refine StructuredFamily.eq_of_value_eq (Slices.suspBordism_point 0) fun p hp hp' ↦ ?_
  let v : Fin k → Ambient k := fun i ↦ (0, Pi.single i 1)
  let s : Fin (k + 1) → Ambient (k + 1) := fun i ↦ (0, Pi.single i 1)
  let g : (slicedType k).Value := (graphVector a b₀.1 v, b₀)
  let w : Fin (k + 1) → Ambient (k + 1) := Slices.suspFrame g
  change (tiltValue ε h w).1 ∘ a.castSucc.succAbove =
    shearVector (fun i ↦ b₀.1 (a.succAbove i)) (-ε⁻¹ * (b₀.1 ⬝ᵥ b₀.1)) s
  have hsum : ∑ j, b₀.1 j • w j = (b₀.1 ⬝ᵥ b₀.1) • s (Fin.last k) := by
    have hg : ∑ j, b₀.1 j • graphVector a b₀.1 v j = 0 := by
      rw [sum_smul_graphVector]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [mul_inv_cancel₀ (hCa _ hb₀C), one_mul, sub_self, zero_smul]
    refine Prod.ext ?_ (funext fun i ↦ ?_)
    · simpa [w, g, s, Slices.suspFrame, Slices.upVec, Prod.fst_sum] using congrArg Prod.fst hg
    · induction i using Fin.lastCases with
      | cast i =>
        simpa [w, g, s, Slices.suspFrame, Slices.upVec, Prod.snd_sum, Fin.castSucc_ne_last] using
          congrFun (congrArg Prod.snd hg) i
      | last => simp [w, g, s, Slices.suspFrame, Slices.upVec, Prod.snd_sum, dotProduct]
  funext i
  induction i using Fin.lastCases with
  | cast i =>
    rw [shearVector_castSucc, Function.comp_apply, Fin.castSucc_succAbove_castSucc]
    change (Fin.snoc w _ : Fin (k + 1 + 1) → Ambient (k + 1)) (a.succAbove i).castSucc = _
    rw [Fin.snoc_castSucc]
    refine Prod.ext ?_ (funext fun j ↦ ?_)
    · simp [w, g, v, s, Slices.suspFrame, Slices.upVec]
    · induction j using Fin.lastCases with
      | cast j =>
        simp [w, g, v, s, Slices.suspFrame, Slices.upVec, Pi.single_apply, Fin.castSucc_ne_last,
          Fin.castSucc_inj]
      | last =>
        simp [w, g, v, s, Slices.suspFrame, Slices.upVec, (Fin.castSucc_ne_last _).symm]
  | last =>
    have hw : ∀ j, (w j).2 (Fin.last k) = b₀.1 j := Slices.suspFrame_last g
    rw [shearVector_last, Function.comp_apply, Fin.succAbove_ne_last_last (Fin.castSucc_ne_last a)]
    change (Fin.snoc w _ : Fin (k + 1 + 1) → Ambient (k + 1)) (Fin.last (k + 1)) = _
    rw [Fin.snoc_last]
    simp only [hw]
    rw [hsum, smul_smul]

/-- **The tilted products over a convex set off a hyperplane**: a target with duals sees them as
an equivalence when framed theories in dimensions `k` and `k + 1` are objects. -/
theorem isWeakEquivalence_precomp_bandPart_of_convex
    {T : SegalGamma ⥤ NUpleSimplicialSpace.{0} (k + 1)} (hT : IsSymmetricMonoidalComplete T)
    (hd : HasDuals T) (hk : 0 < k)
    (hlow : ∀ D : SegalGamma ⥤ NUpleSimplicialSpace.{0} k, IsSymmetricMonoidalComplete D →
      HasDuals D → HigherCat.IsWeakEquivalence (PBordFrGamma.evalPoint k D))
    (htop : HigherCat.IsWeakEquivalence (PBordFrGamma.evalPoint (k + 1) T))
    (hCa : ∀ b ∈ C, b a ≠ 0) (hconv : Convex ℝ C) (hne : C.Nonempty) :
    Canon.IsWeakEquivalence (mapSpace.precomp (bandPart ε h C) (CobordismLow.Local.model T)) := by
  obtain ⟨b, hb⟩ := hne
  let b₀ : LastTimes k := ⟨b, fun e ↦ hCa b hb (congrFun e a)⟩
  have hc : -ε⁻¹ * (b₀.1 ⬝ᵥ b₀.1) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.2 (inv_ne_zero h)) fun e ↦ b₀.2 (dotProduct_self_eq_zero.1 e)
  have hT' := Slices.isSymmetricMonoidalComplete_truncation hT
  have hCa' := castSucc_ne_zero_of_mem_bandSet hCa
  let G := Functor.whiskerLeft (Slices.forgetLast k) (fromFrames a C hCa b₀ hb)
  let R := toFrames a.castSucc (bandSet C) hCa'
  have hG : Canon.IsWeakEquivalence (mapSpace.precomp G (CobordismLow.Local.model T)) :=
    Slices.isWeakEquivalence_precomp_forgetLast (isLocal_fromFrames a C hCa hconv b₀ hb) hT
  have hR : Canon.IsWeakEquivalence (mapSpace.precomp R (CobordismLow.Local.model T)) :=
    isWeakEquivalence_precomp_toFrames a.castSucc (bandSet C) hCa' (convex_bandSet hconv)
      ⟨Fin.snoc b₀.1 0, fun e ↦ b₀.2 (funext fun j ↦ by simpa using congrFun e j.castSucc)⟩
      (by
        change (Fin.snoc b₀.1 0 : Fin (k + 1 + 1) → ℝ) ∘ Fin.castSucc ∈ C
        rw [show (Fin.snoc b₀.1 0 : Fin (k + 1 + 1) → ℝ) ∘ Fin.castSucc = b₀.1 from
          funext fun j ↦ Fin.snoc_castSucc (α := fun _ ↦ ℝ) 0 b₀.1 j]
        exact hb) hT
  have hx : Canon.IsWeakEquivalence (mapSpace.precomp
      (elementMap (F := Slices.forgetLast k ⋙ fieldBord (frameType k k))
        (d := objectIndex (k + 1)) (Assembly.framesPoint k)) (CobordismLow.Local.model T)) := by
    have := Slices.isIso_pointForget k
    rw [← Slices.pointForget_elementMap, Canon.mapSpace.precomp_comp]
    exact (Slices.isWeakEquivalence_precomp_forgetLast_of hT
      (isWeakEquivalence_precomp_framesPoint _ hT'
        (hlow _ hT' (Slices.hasDuals_truncation hk hd)))).comp
      ((CobordismLow.Local.isLocal_of_isIso (Slices.pointForget k)).isWeakEquivalence
        (CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hT))
  have hF : Canon.IsWeakEquivalence
      (mapSpace.precomp (G ≫ bandPart ε h C ≫ R) (CobordismLow.Local.model T)) := by
    refine isWeakEquivalence_precomp_of_vertex _ (d := objectIndex (k + 1))
      (Assembly.framesPoint k) hx ?_
    rw [app_framesPoint ε h a C hCa b₀ hb hc, ← Slices.elementMap_comp,
      Canon.mapSpace.precomp_comp]
    have := isIso_shear (fun i ↦ b₀.1 (a.succAbove i)) _ hc
    exact ((CobordismLow.Local.isLocal_of_isIso _).isWeakEquivalence
      (CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hT)).comp
        (isWeakEquivalence_precomp_framesPoint T hT htop)
  rw [Canon.mapSpace.precomp_comp, Canon.mapSpace.precomp_comp] at hF
  exact (Canon.IsWeakEquivalence.comp_iff_right hR).1
    ((Canon.IsWeakEquivalence.comp_iff_left hG).1 hF)

end CobordismGeneral.Values
