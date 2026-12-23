import Canon.Lemmas.ComplementaryLemmas.KacMoodyGroup.HighestWeight

/-!
# The universal property of highest weight modules

A highest weight module maps to every module over Chevalley generators with the Serre relations, if
this module contains a vector with the properties of the highest weight vector. So every vector of
an integrable module is the image of the product of a highest weight vector and of a lowest weight
vector.
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

open Finsupp

namespace ComplementaryLemmas.KacMoodyGroup

variable {I : Type*} {A : Matrix I I ℤ} {l : I → ℤ}

section Lift

variable {W : Type*} [AddCommGroup W] [Module ℚ W] {f : I → Module.End ℚ W}

/-- A vector `w` with `f_i^(l_i+1) w = 0` is the image of the highest weight vector under a map that
commutes with the `f_i`, if these satisfy the Serre relations. -/
theorem exists_map_opF
    (hf : ∀ i j, i ≠ j → ((LieAlgebra.ad ℚ (Module.End ℚ W) (f i)) ^ (1 - A i j).toNat) (f j) = 0)
    {w : W} (hw : ∀ i (n : ℕ), l i = n → ((f i) ^ (n + 1)) w = 0) :
    ∃ θ : highest A l →ₗ[ℚ] W, θ (top A l) = w ∧ ∀ i v, θ (opF A l i v) = f i (θ v) := by
  let φ : (List I →₀ ℚ) →ₗ[ℚ] W := linearCombination ℚ fun u ↦ (u.map f).prod w
  have h0 : φ (single [] 1) = w := by
    rw [linearCombination_single, one_smul]
    rfl
  have h1 (i : I) (x : List I →₀ ℚ) : φ (wordF i x) = f i (φ x) := by
    induction x using Finsupp.induction_linear with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | single u a =>
      rw [wordF_single, linearCombination_single, linearCombination_single, map_smul, List.map_cons,
        List.prod_cons, Module.End.mul_apply]
  have h2 : relationSpace A l ≤ LinearMap.ker φ := by
    refine relationSpace_le (fun i x hx ↦ ?_) ?_
    · rw [Submodule.mem_comap, LinearMap.mem_ker, h1, LinearMap.mem_ker.1 hx, map_zero]
    · rintro _ (⟨i, n, hn, rfl⟩ | ⟨i, j, hij, y, rfl⟩)
      · exact (map_pow_apply φ.toAddMonoidHom (h1 i) _ _).trans
          ((congrArg ((f i) ^ (n + 1)) h0).trans (hw i n hn))
      · exact (map_ad_pow_apply φ.toAddMonoidHom (h1 i) (h1 j) _ y).trans
          (LinearMap.congr_fun (hf i j hij) _)
  refine ⟨(relationSpace A l).liftQ φ h2, h0, fun i v ↦ ?_⟩
  induction v using Submodule.Quotient.induction_on with
  | H x => exact h1 i x

variable [DecidableEq I] (hA : A.IsGeneralizedCartan) {e h : I → Module.End ℚ W}

/-- The highest weight module maps to every module over Chevalley generators with the Serre
relations that contains a vector with the properties of the highest weight vector. -/
theorem exists_map (H : ChevalleyRelations A e f h)
    (hf : ∀ i j, i ≠ j → ((LieAlgebra.ad ℚ (Module.End ℚ W) (f i)) ^ (1 - A i j).toNat) (f j) = 0)
    {w : W} (hw : ∀ i (n : ℕ), l i = n → ((f i) ^ (n + 1)) w = 0) (he : ∀ i, e i w = 0)
    (hh : ∀ i, h i w = l i • w) : ∃ θ : highest A l →ₗ[ℚ] W, θ (top A l) = w ∧
      (∀ i v, θ (opF A l i v) = f i (θ v)) ∧ ∀ i v, θ (opE l hA i v) = e i (θ v) := by
  obtain ⟨θ, h0, h1⟩ := exists_map_opF hf hw
  have h2 (v : highest A l) :
      (∀ i, θ (opE l hA i v) = e i (θ v)) ∧ ∀ i, θ (opH A l i v) = h i (θ v) := by
    refine highest_induction
      (p := fun v ↦ (∀ i, θ (opE l hA i v) = e i (θ v)) ∧ ∀ i, θ (opH A l i v) = h i (θ v))
      ⟨fun i ↦ by simp only [map_zero], fun i ↦ by simp only [map_zero]⟩
      (fun v w hv hw ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩) (fun a v hv ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩)
      ⟨fun i ↦ ?_, fun i ↦ ?_⟩ (fun j v hv ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩) v
    · rw [map_add, map_add, hv.1, hw.1, map_add, map_add]
    · rw [map_add, map_add, hv.2, hw.2, map_add, map_add]
    · rw [map_smul, map_smul, hv.1, map_smul, map_smul]
    · rw [map_smul, map_smul, hv.2, map_smul, map_smul]
    · rw [opE_top, map_zero, h0, he]
    · rw [opH_top, map_zsmul, h0, hh]
    · have h3 := LinearMap.congr_fun (H.lie_e_f i j) (θ v)
      have h4 := LinearMap.congr_fun ((opRelations l hA).lie_e_f i j) v
      rw [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
        sub_eq_iff_eq_add] at h3 h4
      rw [h4, h1, h3, map_add, h1, hv.1]
      split_ifs
      · rw [hv.2]
      · exact congrArg (· + _) (map_zero θ)
    · have h3 := LinearMap.congr_fun (H.lie_h_f i j) (θ v)
      have h4 := LinearMap.congr_fun ((opRelations l hA).lie_h_f i j) v
      rw [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
        sub_eq_iff_eq_add] at h3 h4
      rw [h4, h1, h3, map_add, h1, hv.2]
      refine congrArg (· + _) ?_
      rw [LinearMap.neg_apply, LinearMap.neg_apply, map_neg, LinearMap.smul_apply,
        LinearMap.smul_apply, map_zsmul, h1]
  exact ⟨θ, h0, h1, fun i v ↦ (h2 v).1 i⟩

end Lift

section Hom

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

/-- The operator `φ ↦ x φ - φ y` on linear maps. -/
def homOp : Module.End ℚ W × Module.End ℚ V →ₗ[ℚ] Module.End ℚ (V →ₗ[ℚ] W) where
  toFun x :=
    { toFun φ := x.1 ∘ₗ φ - φ ∘ₗ x.2
      map_add' φ ψ := by rw [LinearMap.comp_add, LinearMap.add_comp, add_sub_add_comm]
      map_smul' a φ := by
        rw [LinearMap.comp_smul, LinearMap.smul_comp, RingHom.id_apply, smul_sub] }
  map_add' x y := LinearMap.ext fun φ ↦ LinearMap.ext fun v ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sub_apply, LinearMap.comp_apply,
      Prod.fst_add, Prod.snd_add, LinearMap.add_apply, map_add]
    abel
  map_smul' a x := LinearMap.ext fun φ ↦ LinearMap.ext fun v ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sub_apply, LinearMap.comp_apply,
      Prod.smul_fst, Prod.smul_snd, LinearMap.smul_apply, map_smul, RingHom.id_apply, smul_sub]

lemma homOp_apply (x : Module.End ℚ W) (y : Module.End ℚ V) (φ : V →ₗ[ℚ] W) (v : V) :
    homOp (x, y) φ v = x (φ v) - φ (y v) := rfl

/-- The commutators of these operators. -/
lemma lie_homOp (x x' : Module.End ℚ W) (y y' : Module.End ℚ V) :
    ⁅homOp (x, y), homOp (x', y')⁆ = homOp (⁅x, x'⁆, ⁅y, y'⁆) := by
  refine LinearMap.ext fun φ ↦ LinearMap.ext fun v ↦ ?_
  simp only [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, homOp_apply, map_sub]
  abel

/-- The iterated commutators of these operators. -/
lemma ad_pow_homOp (x x' : Module.End ℚ W) (y y' : Module.End ℚ V) (n : ℕ) :
    ((LieAlgebra.ad ℚ (Module.End ℚ (V →ₗ[ℚ] W)) (homOp (x, y))) ^ n) (homOp (x', y')) =
      homOp (((LieAlgebra.ad ℚ (Module.End ℚ W) x) ^ n) x',
        ((LieAlgebra.ad ℚ (Module.End ℚ V) y) ^ n) y') := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [pow_succ', Module.End.mul_apply, ih, LieAlgebra.ad_apply, lie_homOp]

variable [DecidableEq I] {e f h : I → Module.End ℚ W} {e' f' h' : I → Module.End ℚ V}

/-- The relations of Chevalley generators on linear maps. -/
lemma homRelations (H : ChevalleyRelations A e f h) (H' : ChevalleyRelations A e' f' h') :
    ChevalleyRelations A (fun i ↦ homOp (e i, e' i)) (fun i ↦ homOp (f i, f' i))
      fun i ↦ homOp (h i, h' i) where
  lie_h_h i j := by rw [lie_homOp, H.lie_h_h, H'.lie_h_h]; exact map_zero homOp
  lie_h_e i j := by rw [lie_homOp, H.lie_h_e, H'.lie_h_e]; exact map_zsmul homOp _ (e j, e' j)
  lie_h_f i j := by
    rw [lie_homOp, H.lie_h_f, H'.lie_h_f]
    exact (map_neg homOp (A i j • (f j, f' j))).trans
      (congrArg Neg.neg (map_zsmul homOp _ (f j, f' j)))
  lie_e_f i j := by
    rw [lie_homOp, H.lie_e_f, H'.lie_e_f]
    split_ifs
    exacts [rfl, map_zero homOp]

end Hom

section Bilinear

variable [DecidableEq I] (hA : A.IsGeneralizedCartan) {l' : I → ℤ} {V : Type*} [AddCommGroup V]
  [Module ℚ V] {e f h : I → Module.End ℚ V}

/-- Every vector of a module over Chevalley generators with the Serre relations that is killed by
powers of the `e_i` and `f_i` is the image of the product of a highest weight vector and of a lowest
weight vector. -/
theorem exists_bilinear (H : ChevalleyRelations A e f h)
    (hs : ∀ i j, i ≠ j → ((LieAlgebra.ad ℚ (Module.End ℚ V) (e i)) ^ (1 - A i j).toNat) (e j) = 0)
    (hs' : ∀ i j, i ≠ j → ((LieAlgebra.ad ℚ (Module.End ℚ V) (f i)) ^ (1 - A i j).toNat) (f j) = 0)
    {b : V} (he : ∀ i (n : ℕ), l' i = n → ((e i) ^ (n + 1)) b = 0)
    (hf : ∀ i (n : ℕ), l i = n → ((f i) ^ (n + 1)) b = 0) (hh : ∀ i, h i b = (l i - l' i) • b) :
    ∃ Ψ : highest A l →ₗ[ℚ] highest A l' →ₗ[ℚ] V, Ψ (top A l) (top A l') = b ∧
      (∀ i v w, e i (Ψ v w) = Ψ (opE l hA i v) w + Ψ v (opF A l' i w)) ∧
        ∀ i v w, f i (Ψ v w) = Ψ (opF A l i v) w + Ψ v (opE l' hA i w) := by
  obtain ⟨θ, h0, h1⟩ := exists_map_opF hs he
  have K := homRelations H (opRelations l' hA).swap
  have h2 {φ : highest A l' →ₗ[ℚ] V} (hφ : ∀ i, homOp (e i, opF A l' i) φ = 0)
      (hφ' : φ (top A l') = 0) : φ = 0 := by
    refine LinearMap.ext fun v ↦ highest_induction (p := fun v ↦ φ v = 0) (map_zero φ)
      (fun v w hv hw ↦ by rw [map_add, hv, hw, add_zero])
      (fun a v hv ↦ by rw [map_smul, hv, smul_zero]) hφ' (fun i v hv ↦ ?_) v
    have h3 := LinearMap.congr_fun (hφ i) v
    rw [homOp_apply, hv, map_zero, zero_sub] at h3
    exact neg_eq_zero.1 h3
  have h3 (i : I) : homOp (e i, opF A l' i) θ = 0 := LinearMap.ext fun v ↦ by
    rw [homOp_apply, h1, sub_self]
    rfl
  have h4 (i : I) : homOp (h i, (-opH A l') i) θ = l i • θ := by
    refine sub_eq_zero.1 (h2 (fun j ↦ ?_) ?_)
    · have h5 := LinearMap.congr_fun (K.lie_h_e i j) θ
      rw [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, h3,
        map_zero, zero_sub, LinearMap.smul_apply, h3, smul_zero, neg_eq_zero] at h5
      rw [map_sub, h5, map_zsmul, h3, smul_zero, sub_zero]
    · rw [LinearMap.sub_apply, homOp_apply, h0, hh, Pi.neg_apply, LinearMap.neg_apply, map_neg,
        opH_top, map_zsmul, h0, LinearMap.smul_apply, h0]
      module
  have h5 (i : I) (n : ℕ) (hn : l i = n) : ((homOp (f i, opE l' hA i)) ^ (n + 1)) θ = 0 := by
    refine h2 (fun j ↦ ?_) ?_
    · by_cases hj : j = i
      · subst hj
        rw [triple_raise ((K.lie_e_f j j).trans (if_pos rfl)) (by rw [K.lie_h_f, hA.diag]) (h4 j)
          (h3 j), hn, sub_self, mul_zero, zero_smul]
      · have h6 : Commute (homOp (e j, opF A l' j)) (homOp (f i, opE l' hA i)) :=
          commute_iff_lie_eq.2 ((K.lie_e_f j i).trans (if_neg hj))
        rw [← Module.End.mul_apply, (h6.pow_right _).eq, Module.End.mul_apply, h3, map_zero]
    · have h6 (m : ℕ) : ((homOp (f i, opE l' hA i)) ^ m) θ (top A l') = ((f i) ^ m) b := by
        induction m with
        | zero => exact h0
        | succ m ih =>
          rw [pow_succ', Module.End.mul_apply, homOp_apply, ih, opE_top, map_zero, sub_zero,
            pow_succ', Module.End.mul_apply]
      rw [h6, hf i n hn]
  obtain ⟨Ψ, k0, k1, k2⟩ := exists_map hA K (fun i j hij ↦ by
    rw [ad_pow_homOp, hs' i j hij, serre_opE l' hA hij]
    exact map_zero homOp) h5 h3 h4
  refine ⟨Ψ, (LinearMap.congr_fun k0 _).trans h0, fun i v w ↦ ?_, fun i v w ↦ ?_⟩
  · rw [k2, homOp_apply, sub_add_cancel]
  · rw [k1, homOp_apply, sub_add_cancel]

end Bilinear

end ComplementaryLemmas.KacMoodyGroup
