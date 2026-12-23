import Canon.Lemmas.ClassicalLanglands.Mukai.Vanishing.Exterior
import Mathlib.RingTheory.IsTensorProduct

/-!
# Images of base-changed maps of vector spaces

For a map `d : V → W` of vector spaces and an algebra `R`, an element of the base change of `W`
lies in the image of that of `d` if the base changes of the linear forms killing the image of `d`
kill it.

## Main results

* `IsBaseChange.mem_range_of_forall_functional`.
-/

universe u v

open TensorProduct

/-- An element of a base-changed vector space is in the image of a base-changed map if the forms
killing the image kill it. -/
theorem IsBaseChange.mem_range_of_forall_functional {k R : Type u} [Field k] [CommRing R]
    [Algebra k R] {V W V' W' : Type v} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    [AddCommGroup V'] [Module k V'] [Module R V'] [IsScalarTower k R V'] [AddCommGroup W']
    [Module k W'] [Module R W'] [IsScalarTower k R W'] {f : V →ₗ[k] V'} (hf : IsBaseChange R f)
    {g : W →ₗ[k] W'} (hg : IsBaseChange R g) (d : V →ₗ[k] W) (d' : V' →ₗ[R] W')
    (hd : ∀ v, d' (f v) = g (d v)) (w : W')
    (h : ∀ l : W →ₗ[k] k, l ∘ₗ d = 0 → hg.lift (Algebra.linearMap k R ∘ₗ l) w = 0) :
    w ∈ LinearMap.range d' := by
  obtain ⟨x, hx⟩ := LinearMap.mem_range_lTensor_of_forall_functional (Field.toIsField k) d
    (hg.equiv.symm w) fun l hl => by
      refine (TensorProduct.rid k R).injective ?_
      rw [map_zero, ← h l hl]
      conv_rhs => rw [← hg.equiv.apply_symm_apply w]
      induction hg.equiv.symm w with
      | zero => simp
      | tmul r y =>
        rw [hg.equiv_tmul, map_smul, hg.lift_eq]
        simp [Algebra.smul_def, mul_comm]
      | add a b ha hb => simp [ha, hb]
  refine ⟨hf.equiv x, hg.equiv.symm.injective ?_⟩
  rw [← hx]
  clear hx
  induction x with
  | zero => simp
  | tmul r y => simp [hf.equiv_tmul, hd, map_smul, hg.equiv_symm_apply, TensorProduct.smul_tmul']
  | add a b ha hb => simp only [map_add] at ha hb ⊢; rw [ha, hb]

/-- A finite product of base changes is a base change. -/
theorem IsBaseChange.piMap {k R : Type u} [CommRing k] [CommRing R] [Algebra k R] {ι : Type*}
    [Finite ι] {V W : ι → Type v} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)] [∀ i, Module R (W i)]
    [∀ i, IsScalarTower k R (W i)] {f : ∀ i, V i →ₗ[k] W i} (hf : ∀ i, IsBaseChange R (f i)) :
    IsBaseChange R (LinearMap.pi fun i => f i ∘ₗ LinearMap.proj i) := by
  classical
  cases nonempty_fintype ι
  refine IsBaseChange.of_equiv ((TensorProduct.piRight k R R V).trans
    (LinearEquiv.piCongrRight fun i => (hf i).equiv)) fun x => funext fun i => ?_
  simp [(hf i).equiv_tmul]

/-- A family in base changes killed by all extensions of forms killing differences is a
difference. -/
theorem IsBaseChange.exists_eq_sub_of_forall_functional {k R : Type u} [Field k] [CommRing R]
    [Algebra k R] {ι κ : Type} [Finite ι] [Finite κ] {V V' : ι → Type v}
    {W W' : κ → Type v} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [∀ i, AddCommGroup (V' i)]
    [∀ i, Module k (V' i)] [∀ i, Module R (V' i)] [∀ i, IsScalarTower k R (V' i)]
    [∀ j, AddCommGroup (W j)] [∀ j, Module k (W j)] [∀ j, AddCommGroup (W' j)]
    [∀ j, Module k (W' j)] [∀ j, Module R (W' j)] [∀ j, IsScalarTower k R (W' j)]
    {f : ∀ i, V i →ₗ[k] V' i} (hf : ∀ i, IsBaseChange R (f i))
    {g : ∀ j, W j →ₗ[k] W' j} (hg : ∀ j, IsBaseChange R (g j)) (s t : κ → ι)
    (a : ∀ j, V (s j) →ₗ[k] W j) (b : ∀ j, V (t j) →ₗ[k] W j)
    (a' : ∀ j, V' (s j) →ₗ[R] W' j) (b' : ∀ j, V' (t j) →ₗ[R] W' j)
    (ha : ∀ j x, a' j (f (s j) x) = g j (a j x)) (hb : ∀ j x, b' j (f (t j) x) = g j (b j x))
    (z : ∀ j, W' j)
    (hz : ∀ l : (∀ j, W j) →ₗ[k] k,
      (∀ x : ∀ i, V i, l (fun j => a j (x (s j)) - b j (x (t j))) = 0) →
      ∀ Φ : (∀ j, W' j) →+ R, (∀ (r : R) (x : ∀ j, W j),
        Φ (fun j => r • g j (x j)) = r * algebraMap k R (l x)) → Φ z = 0) :
    ∃ h : ∀ i, V' i, ∀ j, z j = a' j (h (s j)) - b' j (h (t j)) := by
  have hg' := IsBaseChange.piMap hg
  obtain ⟨h, hh⟩ := IsBaseChange.mem_range_of_forall_functional (IsBaseChange.piMap hf) hg'
    (LinearMap.pi fun j => a j ∘ₗ LinearMap.proj (s j) - b j ∘ₗ LinearMap.proj (t j))
    (LinearMap.pi fun j => a' j ∘ₗ LinearMap.proj (s j) - b' j ∘ₗ LinearMap.proj (t j))
    (fun x => funext fun j => by simp [ha, hb]) z fun l hl => by
      refine hz l (fun x => ?_) (hg'.lift (Algebra.linearMap k R ∘ₗ l)).toAddMonoidHom fun r x => ?_
      · exact LinearMap.congr_fun hl x
      · change hg'.lift _ (r • LinearMap.pi (fun j => g j ∘ₗ LinearMap.proj j) x) = _
        rw [map_smul, hg'.lift_eq]
        rfl
  exact ⟨h, fun j => (congrFun hh j).symm⟩
