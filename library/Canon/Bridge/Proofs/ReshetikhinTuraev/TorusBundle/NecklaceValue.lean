import Canon.Bridge.Proofs.ReshetikhinTuraev.TimesCircle.LinkValue
import Canon.Bridge.Proofs.ReshetikhinTuraev.TorusBundle.NecklaceForm
import Canon.Bridge.Proofs.ReshetikhinTuraev.TorusBundle.NecklaceMatrix
import Canon.Bridge.Proofs.ReshetikhinTuraev.TorusBundle.NecklaceTrace
import Canon.Bridge.Proofs.SpinModular.Link.ClosureValue

/-!
# The Reshetikhin–Turaev number of a necklace

The formula of Reshetikhin and Turaev gives to a necklace the trace of its monodromy in a linear
lift of the modular representation, times the scalar that normalises the twists to the power of
Rademacher's invariant of the monodromy.

## Main results

* `Canon.SpatialFramedLink.IsNecklaceModel.colouringSum_eq`: the weighted colour sum.
* `Canon.SpatialFramedLink.IsNecklaceModel.linkValue_eq`: the number.
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits
open scoped MatrixGroups

universe w v u

attribute [local instance] Abelian.hasFiniteBiproducts

namespace Canon

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsModularCategory k C]
  [∀ s : SimpleClass C, HasScalarEnd_o k s.rep] [Fintype (SimpleClass C)]

omit [IsAlgClosed k] in
open BraidLine in
/-- The necklace in the Kirby colour on every strand, framed by twists. -/
theorem sum_lineTrace_necklaceLetters [IsFiniteSemisimpleSpherical k C]
    (hd : ∀ s : SimpleClass C, qdim k s.rep ≠ 0) (m : ℕ) (a : Fin (2 * m + 1 + 1) → ℤ)
    (b d : Bool) :
    ∑ g : Fin (2 * m + 1 + 1 + 1) → SimpleClass C,
      (∏ p, qdim k (g p).rep * twistScalar k (g p).rep ^ (Fin.cons 0 a : Fin _ → ℤ) p) *
        lineTrace k SimpleClass.rep (List.ofFn g) (necklaceLetters m b d) =
      sphericalDim k C * ∑ c : Fin (2 * m + 1 + 1) → SimpleClass C,
        ∏ i, twistScalar k (c i).rep ^ a i *
          claspValue k SimpleClass.rep (necklaceClaspSign b i) (c i) (c (i + 1)) := by
  classical
  refine ((Fin.consEquiv fun _ => SimpleClass C).sum_comp _).symm.trans ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  let c' : ℕ → SimpleClass C := fun i => c ⟨i % (2 * m + 1 + 1), Nat.mod_lt _ (by omega)⟩
  have hc : ∀ i : Fin (2 * m + 1 + 1), c' i = c i := fun i =>
    congrArg c (Fin.ext (Nat.mod_eq_of_lt i.isLt))
  have hline : List.ofFn c = (List.range (2 * m + 2)).map c' := by
    refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
    simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
    exact (hc ⟨i, by simpa using h₁⟩).symm
  calc _ = (∏ i, qdim k (c i).rep * twistScalar k (c i).rep ^ a i) *
        ∑ t : SimpleClass C, qdim k t.rep * lineTrace k SimpleClass.rep
          (t :: (List.range (2 * m + 2)).map c') (necklaceLetters m b d) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        show (∏ p, qdim k ((Fin.cons t c : Fin _ → SimpleClass C) p).rep * _) *
          lineTrace k SimpleClass.rep (List.ofFn (Fin.cons t c : Fin _ → SimpleClass C)) _ = _
        rw [List.ofFn_cons, hline, Fin.prod_univ_succ]
        simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ, zpow_zero, mul_one]
        ring
    _ = _ := by
        rw [sum_qdim_mul_lineTrace_necklaceLetters hd m b d c', mul_left_comm,
          ← Fin.prod_univ_eq_prod_range, ← Finset.prod_mul_distrib]
        refine congrArg (_ * ·) (Finset.prod_congr rfl fun i _ => ?_)
        have hnext : c' (((i : ℕ) + 1) % (2 * m + 2)) = c (i + 1) := by
          refine congrArg c (Fin.ext ?_)
          simp [Fin.val_add]
        rw [hc i, hnext]
        have := hd (c i)
        field_simp

omit [∀ s : SimpleClass C, HasScalarEnd_o k s.rep] in
open BraidLine CableFormula ReshetikhinTuraev GrothendieckRing in
/-- A numbered diagram of the closure of a pure word, coloured on the strands, evaluates to the
closed trace of the word read backwards in the dual colours. -/
theorem endScalar_eval_eq_lineTrace [IsFiniteSemisimpleSpherical k C] {n : ℕ}
    {w : List (Fin (n + 1 - 1) × Bool)} {F : SpatialFramedLink}
    {e : Fin (n + 1) ≃ Fin F.numComponents}
    (hF : BraidGroup.IsLabelledClosure (BraidGroup.ofWord w) F e)
    (hw : BraidGroup.toPerm (BraidGroup.ofWord w) = 1)
    {d : SlicedTangle (Fin F.numComponents) (SlicedTangle.NoCoupon (Fin F.numComponents)) [] []}
    (hd : d.IsNumberedDiagram) (g : Fin (n + 1) → SimpleClass C)
    (htop : top (List.ofFn g) (natLetters w.reverse) = List.ofFn g) :
    endScalar k (X := 𝟙_ C) (d.eval (fun i => (dualClass k (g (e.symm i))).rep)
        (SlicedTangle.noCouponMap fun i => (dualClass k (g (e.symm i))).rep)) =
      lineTrace k SimpleClass.rep (List.ofFn g) (natLetters w.reverse) := by
  have := simple_unit k (C := C)
  obtain ⟨Ψ, hΨ⟩ := exists_componentEquiv w (id : Fin (n + 1) → Fin (n + 1)) Function.surjective_id
    fun p q => by
      rw [← Braid.track_perm_eq_strandPerm, BraidWord.track, Equiv.Perm.sameCycle_inv, hw]
      simp
  have hcol : ∀ p, (g ∘ Ψ) (Component.mk w p) = g p := fun p => congrArg g (hΨ p)
  rw [← BraidWord.endScalar_colouredTrace_eq_lineTrace w (g ∘ Ψ) g hcol htop,
    ← RibbonValue.value_loops_eq_eval F hd]
  refine (SpinModular.colouredTrace_eq_value (fun _ => rfl) hF (g ∘ Ψ) _ fun p => ?_).symm
  rw [hcol p, e.symm_apply_apply]
  exact (dualClass_eq_iff k (dualClass k (g p)) (g p)).1 (dualClass_dualClass k (g p))

namespace SpatialFramedLink.IsNecklaceModel

open BraidGroup

variable {L : SpatialFramedLink} {m : ℕ} {a : Fin (2 * (m + 1)) → ℤ} {ε δ : ℤ}
  {e : Fin (2 * (m + 1) + 1) ≃ Fin L.numComponents}

open BraidLine ReshetikhinTuraev in
/-- **The weighted colour sum of a necklace.** -/
theorem colouringSum_eq (hL : L.IsNecklaceModel a ε δ e) (hε : ε * ε = 1) (hδ : δ * δ = 1)
    {D γ : k} (hD : D ^ 2 = sphericalDim k C) (hγ : γ ^ 3 * D = gaussSum k C)
    [DecidableEq (SimpleClass C)] {ρ : SL(2, ℤ) →* GL (SimpleClass C) k}
    (hρS : (ρ ModularGroup.S : Matrix (SimpleClass C) (SimpleClass C) k) =
      D⁻¹ • sMatrixDual k C)
    (hρT : (ρ ModularGroup.T : Matrix (SimpleClass C) (SimpleClass C) k) =
      Matrix.diagonal fun s => twistScalar k s.rep / γ)
    {n : ℕ} {d : SlicedTangle (Fin n) (SlicedTangle.NoCoupon (Fin n)) [] []}
    (hd : d.IsComponentLabelled) (h : d.linkDiagram.RepresentsFramed L) :
    colouringSum k C d hd = D ^ (2 * (m + 1) + 2) * γ ^ (∑ i, a i) *
      (ρ (necklaceWord a) : Matrix (SimpleClass C) (SimpleClass C) k).trace := by
  classical
  have := isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
  have := simple_unit k (C := C)
  have hd0 : ∀ s : SimpleClass C, qdim k s.rep ≠ 0 := fun s =>
    qdim_ne_zero (k := k) s.rep (id_nonzero _)
  have hS := IsModularCategory.isUnit_sMatrix (k := k) (C := C)
  have hD0 : D ≠ 0 := fun h0 => sphericalDim_ne_zero_of_isModularCategory (k := k) (C := C)
    (by rw [← hD, h0]; simp)
  have hγ0 : γ ≠ 0 := fun h0 => gaussSum_ne_zero hS (by rw [← hγ, h0]; simp)
  obtain ⟨φ, hφ, hcl⟩ := hL.1
  set F : SpatialFramedLink := ⟨L.toLink, φ, hφ⟩ with hF
  obtain ⟨d₀, hd₀⟩ := F.exists_isNumberedDiagram
  obtain ⟨d₁, hd₁⟩ := L.exists_isNumberedDiagram
  rw [colouringSum_eq_of_representsFramed k C hd hd₁.isComponentLabelled h hd₁.representsFramed,
    colouringSum_eq_sum_of_framings (M := L.toLink) (φ := φ) (φ' := L.framing) (hφ := hφ)
      (hφ' := L.isFraming) hd₀ hd₁ hd₁.isComponentLabelled]
  obtain ⟨b, rfl⟩ : ∃ b : Bool, ε = cond b 1 (-1) := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hε with rfl | rfl
    exacts [⟨true, rfl⟩, ⟨false, rfl⟩]
  obtain ⟨c, rfl⟩ : ∃ c : Bool, δ = cond c 1 (-1) := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hδ with rfl | rfl
    exacts [⟨true, rfl⟩, ⟨false, rfl⟩]
  -- the strands lie on different components
  have hfix : toPerm (necklaceBraid (m + 1) (cond b 1 (-1)) (cond c 1 (-1))) = 1 :=
    Equiv.ext fun p =>
      e.injective ((hcl.apply_eq_iff _ _).2 (Equiv.Perm.SameCycle.refl _ _).apply_left)
  have hframe : ∀ p, F.framingNumber (e p) = 0 := fun p =>
    hcl.framingNumber_eq_zero (Equiv.Perm.ext_iff.1 hfix p)
  obtain ⟨w, hw, hwl⟩ := exists_word_necklaceBraid m b c
  -- the diagram evaluated on a colouring is the closed trace of the word
  have hperm : toPerm (ofWord w) = 1 := hw.symm ▸ hfix
  refine Eq.trans ?_ (Eq.trans (congrArg (sphericalDim k C * ·)
    (sum_prod_necklace_eq_trace hD0 hγ0 hD hρS hρT m a b)) (by rw [← hD]; ring))
  rw [← sum_lineTrace_necklaceLetters hd0 m a b c]
  let dual : SimpleClass C ≃ SimpleClass C :=
    Function.Involutive.toPerm (GrothendieckRing.dualClass k)
      (GrothendieckRing.dualClass_dualClass k)
  refine Eq.trans (Finset.sum_congr (Finset.ext fun _ => by simp) fun _ _ => rfl)
    (Fintype.sum_equiv (e.arrowCongr dual) _ _ fun g => ?_).symm
  have hg : ∀ p, e.arrowCongr dual g (e p) = GrothendieckRing.dualClass k (g p) := fun p => by
    simp [dual]
    rfl
  have heval := endScalar_eval_eq_lineTrace (k := k) (F := F) (e := e) (hw.symm ▸ hcl) hperm hd₀ g
    (by rw [hwl]; exact top_necklaceLetters m b c _)
  have hcolour : (fun i => (GrothendieckRing.dualClass k (g (e.symm i))).rep) =
      fun i => (e.arrowCongr dual g i).rep :=
    funext fun i => by
      conv_rhs => rw [← e.apply_symm_apply i]
      rw [hg]
  rw [hcolour, hwl] at heval
  refine congrArg₂ (· * ·) ?_ heval.symm
  rw [← Equiv.prod_comp e (fun i => qdim k (e.arrowCongr dual g i).rep),
    ← Equiv.prod_comp e, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [hg, twistScalar_dualClass, qdim_dualClass, hframe, sub_zero, hL.2]
  rfl

/-- **The number of a necklace.** -/
theorem linkValue_eq (hL : L.IsNecklaceModel a ε δ e) (hε : ε * ε = 1) (hδ : δ * δ = 1)
    {D γ : k} (hD : D ^ 2 = sphericalDim k C) (hγ : γ ^ 3 * D = gaussSum k C)
    [DecidableEq (SimpleClass C)] {ρ : SL(2, ℤ) →* GL (SimpleClass C) k}
    (hρS : (ρ ModularGroup.S : Matrix (SimpleClass C) (SimpleClass C) k) =
      D⁻¹ • sMatrixDual k C)
    (hρT : (ρ ModularGroup.T : Matrix (SimpleClass C) (SimpleClass C) k) =
      Matrix.diagonal fun s => twistScalar k s.rep / γ) :
    Modular.linkValue k C D L =
      γ ^ ((∑ i, a i) -
          3 * ((necklaceLinking (a : Fin (2 * m + 1 + 1) → ℤ) ε).map
            (Int.cast : ℤ → ℝ)).signature) *
        (ρ (necklaceWord a) : Matrix (SimpleClass C) (SimpleClass C) k).trace := by
  obtain ⟨d, hd⟩ := L.exists_isNumberedDiagram
  have hS := IsModularCategory.isUnit_sMatrix (k := k) (C := C)
  have hD0 : D ≠ 0 := fun h0 => sphericalDim_ne_zero_of_isModularCategory (k := k) (C := C)
    (by rw [← hD, h0]; simp)
  have hγ0 : γ ≠ 0 := fun h0 => gaussSum_ne_zero hS (by rw [← hγ, h0]; simp)
  have hinv : gaussSumInv k C / D = (γ ^ (3 : ℤ))⁻¹ := by
    have h2 := (gaussSum_mul_gaussSumInv hS).trans hD.symm
    rw [← hγ] at h2
    rw [zpow_ofNat, div_eq_iff hD0, eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ hγ0)]
    refine mul_left_cancel₀ hD0 ?_
    linear_combination h2
  have hm : L.numComponents = 2 * (m + 1) + 1 := (Fin.equiv_iff_eq.1 ⟨e⟩).symm
  rw [Modular.linkValue_eq D hd.isComponentLabelled hd.representsFramed, reshetikhinTuraevFormula,
    hL.sigma_eq, hinv,
    hL.colouringSum_eq hε hδ hD hγ hρS hρT hd.isComponentLabelled hd.representsFramed, hm,
    inv_zpow', ← zpow_mul, mul_neg, sub_eq_add_neg, zpow_add₀ hγ0]
  field_simp

end SpatialFramedLink.IsNecklaceModel

end Canon

end
