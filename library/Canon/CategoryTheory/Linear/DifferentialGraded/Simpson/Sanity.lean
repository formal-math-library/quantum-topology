import Canon.CategoryTheory.Linear.DifferentialGraded.Simpson
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.MonoidAlgebra.Grading
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.CategoryTheory.PEmpty
import Mathlib.CategoryTheory.Preadditive.SingleObj

namespace CategoryTheory

open DGCategory

section General

variable {k : Type*} [CommRing k] {C : Type*} [Category C] [Preadditive C] [Linear k C]
  [DGCategory k C]

/-- The endomorphism algebra of an object is a graded algebra. -/
theorem DGCategory.end_gradedMonoid (X : C) :
    ((1 : End X) : X ⟶ X) ∈ homDeg X X 0 ∧ ∀ {i j : ℕ} {a b : End X}, (a : X ⟶ X) ∈ homDeg X X i →
      (b : X ⟶ X) ∈ homDeg X X j → ((a * b : End X) : X ⟶ X) ∈ homDeg X X (i + j) := by
  refine ⟨id_mem X, fun {i j a b} ha hb => ?_⟩
  have := comp_mem hb ha
  rwa [add_comm] at this

/-- `d` is a graded derivation of `End X`: `d(ab) = d(a) b + (-1)^{|a|} a d(b)` (a one-object d.g.c.
is a dga). -/
theorem DGCategory.d_mul (X : C) {i : ℕ} {a : End X} (b : End X) (ha : a ∈ homDeg X X i) :
    d X X (a * b) = (show End X from d X X a) * b + (-1 : k) ^ i • (a * show End X from d X X b) :=
  d_comp b ha

/-- `d` of a homogeneous morphism is a cycle (so `Ext` is cycles modulo a submodule of cycles). -/
theorem DGCategory.d_mem_cycles {X Y : C} {i : ℕ} {f : X ⟶ Y} (hf : f ∈ homDeg X Y i) :
    d X Y f ∈ cycles (i + 1) X Y :=
  Submodule.mem_inf.2 ⟨d_mem hf, LinearMap.mem_ker.2 (d_d f)⟩

namespace DGCategory.Extension.Splitting

variable {M N : C} {E : Extension M N} (s : Extension.Splitting E.a E.b)

theorem dh_b : d N E.U s.h ≫ E.b = 0 := by
  simpa [s.h_b, d_id, E.d_b] using (d_comp s.h E.b_mem).symm

theorem a_dg : E.a ≫ d E.U M s.g = 0 := by
  simpa [s.a_g, d_id, E.d_a] using (d_comp E.a s.g_mem).symm

theorem dg_a_add_b_dh : d E.U M s.g ≫ E.a + E.b ≫ d N E.U s.h = 0 := by
  have h3 : d E.U E.U (s.g ≫ E.a) + d E.U E.U (E.b ≫ s.h) = 0 := by
    rw [← map_add, s.sum, d_id]
  rw [d_comp s.g E.a_mem, d_comp E.b s.h_mem] at h3
  simpa [E.d_a, E.d_b] using h3

/-- Simpson: `d(δ) = 0`. -/
theorem d_δ : d N M s.δ = 0 := by
  rw [δ, d_comp (d N E.U s.h) s.g_mem, d_d, Limits.zero_comp, smul_zero, add_zero]
  calc d N E.U s.h ≫ d E.U M s.g = d N E.U s.h ≫ (s.g ≫ E.a + E.b ≫ s.h) ≫ d E.U M s.g := by
        rw [s.sum, Category.id_comp]
    _ = 0 := by
        simp only [Preadditive.add_comp, Category.assoc, s.a_dg,
          Limits.comp_zero, zero_add]
        rw [← Category.assoc, s.dh_b, Limits.zero_comp]

/-- `δ = g d(h)` is a degree-one cycle, so it has a class in `Ext^1(N, M)`. -/
theorem δ_mem_cycles : s.δ ∈ cycles 1 N M :=
  Submodule.mem_inf.2 ⟨by simpa [δ] using comp_mem (d_mem s.h_mem) s.g_mem,
    LinearMap.mem_ker.2 s.d_δ⟩

/-- Simpson: `a δ = d(h)`. -/
theorem δ_a : s.δ ≫ E.a = d N E.U s.h := by
  rw [δ, Category.assoc, eq_sub_of_add_eq s.sum, Preadditive.comp_sub, Category.comp_id,
    ← Category.assoc, s.dh_b, Limits.zero_comp, sub_zero]

/-- `δ b = -d(g)` (Simpson prints `δ b = d(g)`). -/
theorem b_δ : E.b ≫ s.δ = -d E.U M s.g := by
  have h : E.b ≫ d N E.U s.h = -(d E.U M s.g ≫ E.a) := by
    have := s.dg_a_add_b_dh
    rw [add_comm] at this
    exact eq_neg_of_add_eq_zero_left this
  rw [δ, ← Category.assoc, h, Preadditive.neg_comp, Category.assoc, s.a_g, Category.comp_id]

end DGCategory.Extension.Splitting

/-- A functor of d.g.c.'s sends cycles to cycles (so it induces maps on `Ext`). -/
theorem DGFunctor.map_mem_cycles {D : Type*} [Category D] [Preadditive D] [Linear k D]
    [DGCategory k D] (F : DGFunctor k C D) {i : ℕ} {X Y : C} {z : X ⟶ Y}
    (hz : z ∈ cycles i X Y) : F.map z ∈ cycles i (F.obj X) (F.obj Y) := by
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hz
  refine Submodule.mem_inf.2 ⟨F.map_mem h1, LinearMap.mem_ker.2 ?_⟩
  rw [← F.map_d, LinearMap.mem_ker.1 h2]
  simpa using F.map_smul (0 : k) (0 : X ⟶ Y)

/-- A natural isomorphism makes `F X` and `G X` isomorphic in the d.g.c. sense. -/
theorem DGFunctor.NatIso.isomorphic {D : Type*} [Category D] [Preadditive D] [Linear k D]
    [DGCategory k D] {F G : DGFunctor k C D} (γ : F.NatIso G) (X : C) :
    Isomorphic (F.obj X) (G.obj X) :=
  ⟨γ.app X, γ.app_mem X, γ.d_app X⟩

variable (k C) in
/-- The identity functor of a d.g.c.. -/
def DGFunctor.identity : DGFunctor k C C where
  toFunctor := 𝟭 C
  map_add _ _ := rfl
  map_smul _ _ := rfl
  map_mem h := h
  map_d _ := rfl

/-- Identity components form a natural isomorphism of d.g.c. functors. -/
theorem DGFunctor.natIso_refl : Nonempty ((DGFunctor.identity k C).NatIso (DGFunctor.identity k C)) :=
  ⟨{ app := fun X => Iso.refl _
     app_mem := fun X => id_mem X
     d_app := fun X => d_id X
     naturality := fun f => by simp }⟩

/-- Every morphism splits as a degree-`0` part plus a sum of parts of positive degree. -/
theorem DGCategory.exists_deg_zero_split {X Y : C} (f : X ⟶ Y) :
    ∃ f0 ∈ homDeg X Y 0, f - f0 ∈ ⨆ n, homDeg X Y (n + 1) := by
  have hf : f ∈ ⨆ n, homDeg X Y n := by
    rw [(isInternal X Y).submodule_iSup_eq_top]; exact Submodule.mem_top
  refine Submodule.iSup_induction _ (motive := fun f => ∃ f0 ∈ homDeg X Y 0,
    f - f0 ∈ ⨆ n, homDeg X Y (n + 1)) hf ?_ ?_ ?_
  · intro n x hx
    rcases n with _ | m
    · exact ⟨x, hx, by rw [sub_self]; exact zero_mem _⟩
    · exact ⟨0, zero_mem _, by rw [sub_zero]; exact Submodule.mem_iSup_of_mem m hx⟩
  · exact ⟨0, zero_mem _, by rw [sub_zero]; exact zero_mem _⟩
  · rintro x y ⟨x0, hx0, hx⟩ ⟨y0, hy0, hy⟩
    exact ⟨x0 + y0, add_mem hx0 hy0, by rw [add_sub_add_comm]; exact add_mem hx hy⟩

/-- The inverse of an isomorphism of degree `0` has degree `0`. -/
theorem DGCategory.inv_mem_of_iso {X Y : C} (e : X ≅ Y) (he : e.hom ∈ homDeg X Y 0) :
    e.inv ∈ homDeg Y X 0 := by
  obtain ⟨i0, hi0, hr⟩ := exists_deg_zero_split e.inv
  have h1 : e.hom ≫ (e.inv - i0) ∈ homDeg X X 0 := by
    rw [Preadditive.comp_sub, e.hom_inv_id]
    exact sub_mem (id_mem X) (by simpa using comp_mem he hi0)
  have h2 : e.hom ≫ (e.inv - i0) ∈ ⨆ n, homDeg X X (n + 1) := by
    refine Submodule.iSup_induction _
      (motive := fun r => e.hom ≫ r ∈ ⨆ n, homDeg X X (n + 1)) hr ?_ ?_ ?_
    · intro n x hx
      exact Submodule.mem_iSup_of_mem n (by simpa using comp_mem he hx)
    · rw [Limits.comp_zero]; exact zero_mem _
    · intro x y hx hy; rw [Preadditive.comp_add]; exact add_mem hx hy
  have hdisj : Disjoint (homDeg X X 0) (⨆ n, homDeg X X (n + 1)) :=
    ((isInternal X X).submodule_iSupIndep 0).mono_right
      (iSup_le fun n => le_iSup₂_of_le (n + 1) (Nat.succ_ne_zero n) le_rfl)
  have h4 : e.inv - i0 = 0 := by
    rw [← cancel_epi e.hom, Submodule.disjoint_def.mp hdisj _ h1 h2, Limits.comp_zero]
  rw [sub_eq_zero.mp h4]; exact hi0

/-- The inverse of a closed isomorphism of degree `0` is closed. -/
theorem DGCategory.d_inv_of_iso {X Y : C} (e : X ≅ Y) (he : e.hom ∈ homDeg X Y 0)
    (hd : d X Y e.hom = 0) : d Y X e.inv = 0 := by
  have h := d_comp e.inv he
  rw [Iso.inv_hom_id, d_id, hd, Limits.comp_zero, zero_add, pow_zero, one_smul] at h
  exact (cancel_mono e.hom).mp (by rw [← h, Limits.zero_comp])

/-- Isomorphism of objects in the d.g.c. sense is symmetric. -/
theorem DGCategory.Isomorphic.symm {X Y : C} (h : Isomorphic X Y) : Isomorphic Y X := by
  obtain ⟨e, he, hd⟩ := h
  exact ⟨e.symm, inv_mem_of_iso e he, d_inv_of_iso e he hd⟩

/-- Isomorphism of objects in the d.g.c. sense is transitive. -/
theorem DGCategory.Isomorphic.trans {X Y Z : C} (h1 : Isomorphic X Y) (h2 : Isomorphic Y Z) :
    Isomorphic X Z := by
  obtain ⟨e1, m1, d1⟩ := h1
  obtain ⟨e2, m2, d2⟩ := h2
  refine ⟨e1 ≪≫ e2, by simpa using comp_mem m1 m2, ?_⟩
  rw [Iso.trans_hom, d_comp _ m2, d2, d1, Limits.comp_zero, Limits.zero_comp, smul_zero,
    add_zero]

/-- A natural isomorphism of d.g.c. functors has an inverse (its inverse components are again
closed of degree `0`). -/
def DGFunctor.NatIso.symm {D : Type*} [Category D] [Preadditive D] [Linear k D]
    [DGCategory k D] {F G : DGFunctor k C D} (γ : F.NatIso G) : G.NatIso F where
  app X := (γ.app X).symm
  app_mem X := inv_mem_of_iso _ (γ.app_mem X)
  d_app X := d_inv_of_iso _ (γ.app_mem X) (γ.d_app X)
  naturality {X Y} f := by
    change G.map f ≫ (γ.app Y).inv = (γ.app X).inv ≫ F.map f
    rw [Iso.comp_inv_eq, Category.assoc, γ.naturality f, Iso.inv_hom_id_assoc]

/-- The identity functor is quasi-fully-faithful. -/
theorem DGFunctor.quasiFullyFaithful_identity : (DGFunctor.identity k C).QuasiFullyFaithful :=
  fun i X Y => ⟨fun z _ hz => hz, fun w hw => ⟨w, hw, by
    change w - w ∈ _
    rw [sub_self]; exact Submodule.zero_mem _⟩⟩

/-- The identity functor is a quasi-equivalence. -/
theorem DGFunctor.isQuasiEquivalence_identity : (DGFunctor.identity k C).IsQuasiEquivalence :=
  ⟨DGFunctor.quasiFullyFaithful_identity, fun Y => ⟨Y, Iso.refl Y, id_mem Y, d_id Y⟩⟩

/-- On `a ∈ Hom^i`, `gradedScale c` is multiplication by `c i`. -/
theorem DGCategory.gradedScale_of_mem (c : ℕ → k) {X Y : C} {i : ℕ} {f : X ⟶ Y}
    (hf : f ∈ homDeg X Y i) : gradedScale c X Y f = c i • f := by
  have h : (LinearEquiv.ofBijective (DirectSum.coeLinearMap (homDeg X Y)) (isInternal X Y)).symm f
      = DirectSum.lof k ℕ (fun i => homDeg X Y i) i ⟨f, hf⟩ := by
    rw [LinearEquiv.symm_apply_eq]
    exact (by simp : DirectSum.coeLinearMap (homDeg X Y)
      (DirectSum.lof k ℕ (fun i => homDeg X Y i) i ⟨f, hf⟩) = f).symm
  simp [gradedScale, h]

open TensorProduct in
/-- `d(a ⊠ a') = d(a) ⊠ a' + (-1)^{|a|} a ⊠ d(a')` on homogeneous `a`. -/
theorem DGCategory.extTensorD_tmul {U U' V V' : C} {i : ℕ} {a : U ⟶ V} (ha : a ∈ homDeg U V i)
    (a' : U' ⟶ V') :
    extTensorD U U' V V' (a ⊗ₜ a') = d U V a ⊗ₜ a' + (-1 : k) ^ i • (a ⊗ₜ d U' V' a') := by
  simp only [extTensorD, LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_apply,
    gradedScale_of_mem _ ha, TensorProduct.smul_tmul']

/-- `d ∘ parity = - parity ∘ d`. -/
theorem DGCategory.d_parity {X Y : C} (f : X ⟶ Y) :
    d X Y (parity X Y f) = -parity X Y (d X Y f) := by
  have hf : f ∈ ⨆ i, homDeg X Y i := by
    rw [(isInternal X Y).submodule_iSup_eq_top]; exact Submodule.mem_top
  refine Submodule.iSup_induction _ (motive := fun f => d X Y (parity X Y f) =
    -parity X Y (d X Y f)) hf (fun i x hx => ?_) (by simp) (fun x y hx hy => ?_)
  · rw [gradedScale_of_mem _ hx, gradedScale_of_mem _ (d_mem hx), map_smul, pow_succ]
    simp
  · simp only [map_add, hx, hy, neg_add]

open TensorProduct in
/-- The differential of `V ⊠ V` squares to zero. -/
theorem DGCategory.extTensorD_extTensorD (U U' V V' : C) (x : ExtTensorHom k U U' V V') :
    extTensorD U U' V V' (extTensorD U U' V V' x) = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a a' =>
    simp [extTensorD, d_d, d_parity, TensorProduct.neg_tmul]
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]

open TensorProduct in
/-- Koszul sign: `(b ⊗ b') ≫ (a ⊗ a') = (-1)^{|b||a'|} (b ≫ a) ⊗ (b' ≫ a')` on homogeneous `b, a'`. -/
theorem DGCategory.extTensorComp_tmul {U U' V V' W W' : C} {i j : ℕ} {b : U ⟶ V} (b' : U' ⟶ V')
    (a : V ⟶ W) {a' : V' ⟶ W'} (hb : b ∈ homDeg U V j) (ha' : a' ∈ homDeg V' W' i) :
    extTensorComp U U' V V' W W' (b ⊗ₜ b') (a ⊗ₜ a') =
      (-1 : k) ^ (j * i) • ((b ≫ a) ⊗ₜ (b' ≫ a')) := by
  rcases Nat.even_or_odd j with hj | hj
  · simp [extTensorComp, gradedScale_of_mem _ hb, hj, Even.mul_right hj i]
  · simp [extTensorComp, gradedScale_of_mem _ hb, gradedScale_of_mem _ ha',
      Nat.not_even_iff_odd.2 hj, pow_mul, Odd.neg_one_pow hj, TensorProduct.tmul_smul]

open TensorProduct in
/-- `a ⊗ a'` with `a ∈ Hom^i`, `a' ∈ Hom^j` lies in `Hom^{i+j}` of `V ⊠ V`. -/
theorem DGCategory.tmul_mem_extTensorHomDeg {U U' V V' : C} {i j : ℕ} {a : U ⟶ V}
    {a' : U' ⟶ V'} (ha : a ∈ homDeg U V i) (ha' : a' ∈ homDeg U' V' j) :
    a ⊗ₜ[k] a' ∈ extTensorHomDeg U U' V V' (i + j) :=
  Submodule.mem_iSup_of_mem (i, j)
    (Submodule.mem_iSup_of_mem rfl (Submodule.apply_mem_map₂ _ ha ha'))

/-- The differential of `V ⊠ V` raises the degree by one. -/
theorem DGCategory.extTensorD_mem {U U' V V' : C} {n : ℕ} {x : ExtTensorHom k U U' V V'}
    (hx : x ∈ extTensorHomDeg U U' V V' n) :
    extTensorD U U' V V' x ∈ extTensorHomDeg U U' V V' (n + 1) := by
  revert x
  change extTensorHomDeg U U' V V' n ≤
    (extTensorHomDeg U U' V V' (n + 1)).comap (extTensorD U U' V V')
  refine iSup₂_le fun p hp => Submodule.map₂_le.2 fun a ha a' ha' => ?_
  rw [Submodule.mem_comap, TensorProduct.mk_apply, extTensorD_tmul ha]
  refine add_mem ?_ (Submodule.smul_mem _ _ ?_)
  · have := tmul_mem_extTensorHomDeg (k := k) (d_mem ha) ha'
    rwa [show p.1 + 1 + p.2 = n + 1 by omega] at this
  · have := tmul_mem_extTensorHomDeg (k := k) ha (d_mem ha')
    rwa [show p.1 + (p.2 + 1) = n + 1 by omega] at this

end General

instance {R : Type} [Ring R] [Algebra ℚ R] : Linear ℚ (SingleObj R) where
  homModule _ _ := inferInstanceAs (Module ℚ R)
  smul_comp _ _ _ r f g := mul_smul_comm r g f
  comp_smul _ _ _ f r g := smul_mul_assoc r g f

/-- The grading concentrated in degree `0`. -/
theorem isInternal_concentrated {M : Type*} [AddCommGroup M] [Module ℚ M] :
    DirectSum.IsInternal (fun i : ℕ => if i = 0 then (⊤ : Submodule ℚ M) else ⊥) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨fun i => ?_, eq_top_iff.2 (le_iSup_of_le 0 (by simp))⟩
  by_cases hi : i = 0
  · subst hi
    refine Disjoint.mono_right (iSup₂_le fun j hj => ?_) disjoint_bot_right
    simp [hj]
  · simp [hi]

/-- A `ℚ`-algebra `R` as a one-object d.g.c. concentrated in degree `0`, with `d = 0`. -/
instance concentratedDG (R : Type) [CommRing R] [Algebra ℚ R] : DGCategory ℚ (SingleObj R) where
  homDeg _ _ i := if i = 0 then ⊤ else ⊥
  isInternal _ _ := isInternal_concentrated
  id_mem _ := by simp
  comp_mem := by
    intro X Y Z i j f g hf hg
    by_cases hi : i = 0
    · by_cases hj : j = 0
      · subst hi hj; simp
      · simp only [hj, if_false, Submodule.mem_bot] at hg
        rw [hg, Limits.comp_zero]; exact Submodule.zero_mem _
    · simp only [hi, if_false, Submodule.mem_bot] at hf
      rw [hf, Limits.zero_comp]; exact Submodule.zero_mem _
  d _ _ := 0
  d_mem _ := by simp
  d_d _ := rfl
  d_id _ := rfl
  d_comp _ _ _ := by simp

/-- The ring `ℚ[ℕ]` of polynomials in `x`, graded by degree. -/
abbrev Pol := AddMonoidAlgebra ℚ ℕ

/-- The differential `d(xⁿ) = xⁿ⁺¹` for `n` odd, `0` for `n` even (so `dx = x²`). -/
noncomputable def kd : Pol →ₗ[ℚ] Pol :=
  Finsupp.linearCombination ℚ (fun n : ℕ => if Odd n then AddMonoidAlgebra.single (n + 1) (1 : ℚ)
    else 0) ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap

theorem kd_single (n : ℕ) (c : ℚ) :
    kd (AddMonoidAlgebra.single n c) = if Odd n then AddMonoidAlgebra.single (n + 1) c else 0 := by
  split_ifs with h <;>
    simp [kd, AddMonoidAlgebra.coeff_single, Finsupp.linearCombination_single, h]

theorem mem_grade_single {i : ℕ} {f : Pol} (hf : f ∈ AddMonoidAlgebra.grade ℚ i) :
    ∃ c : ℚ, f = AddMonoidAlgebra.single i c := by
  obtain ⟨c, rfl⟩ := (AddMonoidAlgebra.mem_grade_iff' (R := ℚ) (m := i) (a := f)).1 hf
  exact ⟨c, rfl⟩

theorem kd_mul {i : ℕ} (f : Pol) {g : Pol} (hg : g ∈ AddMonoidAlgebra.grade ℚ i) :
    kd (g * f) = kd g * f + (-1 : ℚ) ^ i • (g * kd f) := by
  obtain ⟨c, rfl⟩ := mem_grade_single hg
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂, smul_add]; abel
  | single j e =>
    have e1 : i + 1 + j = i + j + 1 := by omega
    have e2 : i + (j + 1) = i + j + 1 := by omega
    rcases Nat.even_or_odd i with hi | hi <;> rcases Nat.even_or_odd j with hj | hj <;>
      simp [AddMonoidAlgebra.single_mul_single, kd_single, e1, e2, Nat.odd_add, hi, hj,
        Nat.not_odd_iff_even.2, Odd.neg_one_pow]

/-- The dga `ℚ[x]`, `|x| = 1`, `dx = x²`, as a one-object d.g.c. -/
noncomputable instance koszulDG : DGCategory ℚ (SingleObj Pol) where
  homDeg _ _ i := AddMonoidAlgebra.grade ℚ i
  isInternal _ _ := AddMonoidAlgebra.grade.isInternal
  id_mem _ := by
    change AddMonoidAlgebra.single 0 (1 : ℚ) ∈ _
    exact AddMonoidAlgebra.single_mem_grade _ _
  comp_mem := by
    intro X Y Z i j f g hf hg
    obtain ⟨c, rfl⟩ := mem_grade_single hf
    obtain ⟨e, rfl⟩ := mem_grade_single hg
    change AddMonoidAlgebra.single j e * AddMonoidAlgebra.single i c ∈ AddMonoidAlgebra.grade ℚ _
    rw [AddMonoidAlgebra.single_mul_single, add_comm]
    exact AddMonoidAlgebra.single_mem_grade _ _
  d _ _ := kd
  d_mem := by
    intro X Y i f hf
    obtain ⟨c, rfl⟩ := mem_grade_single hf
    change kd _ ∈ _
    rw [kd_single]; split_ifs
    · exact AddMonoidAlgebra.single_mem_grade _ _
    · exact Submodule.zero_mem _
  d_d f := by
    change kd (kd f) = 0
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add f₁ f₂ h₁ h₂ => simp [h₁, h₂]
    | single n c =>
      rw [kd_single]; split_ifs with h
      · rw [kd_single, if_neg (by simpa [Nat.odd_add_one] using h)]
      · simp
  d_id _ := by
    change kd (AddMonoidAlgebra.single 0 1) = 0
    simp [kd_single]
  d_comp f _ hg := kd_mul f hg

local notation "⋆" => SingleObj.star Pol

/-- In the dga `ℚ[x]`, `d x = x²`. -/
theorem koszul_d_x :
    d ⋆ ⋆ (AddMonoidAlgebra.single 1 (1 : ℚ) : Pol) = AddMonoidAlgebra.single 2 1 := by
  change kd _ = _
  simp [kd_single]

/-- `Ext²(⋆, ⋆) = 0` for `ℚ[x]`, `dx = x²`: the cycle `x²` is the boundary `d x`. -/
theorem koszul_ext_two_subsingleton : Subsingleton (Ext 2 ⋆ ⋆) := by
  have key : ∀ q : Ext 2 ⋆ ⋆, q = 0 := by
    intro q
    obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [Submodule.Quotient.mk_eq_zero]
    obtain ⟨h1, -⟩ := Submodule.mem_inf.1 hz
    obtain ⟨c, rfl⟩ := mem_grade_single h1
    refine Submodule.mem_comap.2 (Submodule.mem_inf.2 ⟨h1, LinearMap.mem_range.2
      ⟨AddMonoidAlgebra.single 1 c, ?_⟩⟩)
    change kd _ = _
    simp [kd_single]
  exact ⟨fun p q => (key p).trans (key q).symm⟩

/-- `Ext⁰(⋆, ⋆) ≠ 0` for `ℚ[x]`: the class of the identity is nonzero. -/
theorem koszul_ext_zero_id_ne_zero :
    (Submodule.Quotient.mk ⟨𝟙 ⋆, Submodule.mem_inf.2 ⟨id_mem ⋆, LinearMap.mem_ker.2 (d_id ⋆)⟩⟩ :
      Ext 0 ⋆ ⋆) ≠ 0 := by
  rw [Ne, Submodule.Quotient.mk_eq_zero]
  intro h
  obtain ⟨y, hy⟩ := LinearMap.mem_range.1 (Submodule.mem_inf.1 (Submodule.mem_comap.1 h)).2
  have hc : ∀ y : Pol, (kd y).coeff 0 = 0 := by
    intro y
    induction y using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add f₁ f₂ h₁ h₂ => simp [h₁, h₂]
    | single n c =>
      rw [kd_single]; split_ifs <;> simp [AddMonoidAlgebra.coeff_single]
  have := hc y
  change kd y = (1 : Pol) at hy
  rw [hy, AddMonoidAlgebra.one_def] at this
  simp [AddMonoidAlgebra.coeff_single] at this

/-- Non-instance: `ℚ[x]` (one object, no direct sums) is not complete: `0 ∈ Ext¹` is not the class
of any extension, since `ℚ[x]` is commutative. -/
theorem koszul_not_isComplete : ¬ IsComplete ℚ (SingleObj Pol) := by
  intro h
  obtain ⟨E, s, -, -⟩ := h ⋆ ⋆ 0
  have h1 : @HMul.hMul Pol Pol Pol _ s.g E.a = 1 := s.a_g
  have h2 : @HMul.hMul Pol Pol Pol _ E.b s.h = 1 := s.h_b
  have h3 : @HMul.hMul Pol Pol Pol _ E.a s.g + @HMul.hMul Pol Pol Pol _ s.h E.b = 1 := s.sum
  have key : (1 : Pol) + 1 = 1 := by
    calc (1 : Pol) + 1 = @HMul.hMul Pol Pol Pol _ s.g E.a + @HMul.hMul Pol Pol Pol _ E.b s.h := by
          rw [h1, h2]
      _ = @HMul.hMul Pol Pol Pol _ E.a s.g + @HMul.hMul Pol Pol Pol _ s.h E.b := by ring
      _ = 1 := h3
  simp at key

/-- Degenerate: in `ℚ[x]` there is no extension of `⋆` by `⋆` (a splitting, which every extension
has, would give `1 + 1 = 1` in a commutative ring). -/
theorem koszul_isEmpty_extension : IsEmpty (Extension ⋆ ⋆) := by
  refine ⟨fun E => ?_⟩
  obtain ⟨s⟩ := E.exists_splitting
  have h1 : @HMul.hMul Pol Pol Pol _ s.g E.a = 1 := s.a_g
  have h2 : @HMul.hMul Pol Pol Pol _ E.b s.h = 1 := s.h_b
  have h3 : @HMul.hMul Pol Pol Pol _ E.a s.g + @HMul.hMul Pol Pol Pol _ s.h E.b = 1 := s.sum
  have key : (1 : Pol) + 1 = 1 := by
    calc (1 : Pol) + 1 = @HMul.hMul Pol Pol Pol _ s.g E.a + @HMul.hMul Pol Pol Pol _ E.b s.h := by
          rw [h1, h2]
      _ = @HMul.hMul Pol Pol Pol _ E.a s.g + @HMul.hMul Pol Pol Pol _ s.h E.b := by ring
      _ = 1 := h3
  simp at key

/-- The unit `ℚ → ℚ[X]` (both concentrated in degree `0`, `d = 0`) as a d.g.c. functor. -/
noncomputable def unitPoly : DGFunctor ℚ (SingleObj ℚ) (SingleObj (Polynomial ℚ)) where
  obj _ := SingleObj.star _
  map f := Polynomial.C (R := ℚ) f
  map_id _ := Polynomial.C_1
  map_comp f g := Polynomial.C_mul
  map_add f g := Polynomial.C_add
  map_smul r f := by
    change Polynomial.C (R := ℚ) (@HMul.hMul ℚ ℚ ℚ _ r f) = r • Polynomial.C (R := ℚ) f
    rw [Polynomial.C_mul, Polynomial.smul_eq_C_mul]
  map_mem := by
    intro X Y i f hf
    change f ∈ (if i = 0 then ⊤ else ⊥ : Submodule ℚ ℚ) at hf
    change Polynomial.C (R := ℚ) f ∈ (if i = 0 then ⊤ else ⊥ : Submodule ℚ (Polynomial ℚ))
    by_cases hi : i = 0
    · simp [hi]
    · have hf' : f = 0 := by simpa [hi] using hf
      simp [hi, hf']
  map_d _ := by
    change Polynomial.C (R := ℚ) 0 = 0
    simp

/-- Non-instance: `ℚ → ℚ[X]` is injective but not surjective on `Ext⁰`, so not quasi-fully-faithful. -/
theorem unitPoly_not_quasiFullyFaithful : ¬ unitPoly.QuasiFullyFaithful := by
  intro h
  obtain ⟨z, -, hz⟩ := (h 0 (SingleObj.star ℚ) (SingleObj.star ℚ)).2 (Polynomial.X : Polynomial ℚ)
    (Submodule.mem_inf.2 ⟨by
      change _ ∈ (if (0 : ℕ) = 0 then ⊤ else ⊥ : Submodule ℚ (Polynomial ℚ)); simp,
      LinearMap.mem_ker.2 rfl⟩)
  obtain ⟨y, hy⟩ := LinearMap.mem_range.1 (Submodule.mem_inf.1 hz).2
  change (0 : Polynomial ℚ) = Polynomial.C (R := ℚ) z - Polynomial.X at hy
  exact Polynomial.X_ne_C (R := ℚ) z (sub_eq_zero.1 hy.symm).symm

section SplitExtension

open Limits

/-- `ModuleCat ℚ` concentrated in degree `0`, with `d = 0` (used only as a local instance). -/
@[instance_reducible]
noncomputable def moduleCatDG : DGCategory ℚ (ModuleCat.{0} ℚ) where
  homDeg _ _ i := if i = 0 then ⊤ else ⊥
  isInternal _ _ := isInternal_concentrated
  id_mem _ := by simp
  comp_mem := by
    intro X Y Z i j f g hf hg
    by_cases hi : i = 0
    · by_cases hj : j = 0
      · subst hi hj; simp
      · simp only [hj, if_false, Submodule.mem_bot] at hg
        rw [hg, Limits.comp_zero]; exact Submodule.zero_mem _
    · simp only [hi, if_false, Submodule.mem_bot] at hf
      rw [hf, Limits.zero_comp]; exact Submodule.zero_mem _
  d _ _ := 0
  d_mem _ := by simp
  d_d _ := rfl
  d_id _ := rfl
  d_comp _ _ _ := by simp

attribute [local instance] moduleCatDG

theorem mem_homDeg_zero_moduleCat {X Y : ModuleCat.{0} ℚ} (f : X ⟶ Y) : f ∈ homDeg X Y 0 :=
  Submodule.mem_top

/-- The splitting `(biprod.fst, biprod.inr)` of `M → M ⊞ N → N`. -/
noncomputable def splitExtSplitting (M N : ModuleCat.{0} ℚ) :
    Extension.Splitting (biprod.inl : M ⟶ M ⊞ N) (biprod.snd : M ⊞ N ⟶ N) where
  g := biprod.fst
  h := biprod.inr
  g_mem := mem_homDeg_zero_moduleCat _
  h_mem := mem_homDeg_zero_moduleCat _
  a_g := biprod.inl_fst
  h_b := biprod.inr_snd
  h_g := biprod.inr_fst
  sum := biprod.total

/-- The split extension `M → M ⊞ N → N`. -/
noncomputable def splitExt (M N : ModuleCat.{0} ℚ) : Extension M N where
  U := M ⊞ N
  a := biprod.inl
  b := biprod.snd
  a_mem := mem_homDeg_zero_moduleCat _
  b_mem := mem_homDeg_zero_moduleCat _
  d_a := rfl
  d_b := rfl
  a_b := biprod.inl_snd
  exists_splitting := ⟨splitExtSplitting M N⟩

/-- Positive instance: the direct-sum extension `M → M ⊞ N → N` is an extension, of class `0`. -/
theorem splitExt_hasClass_zero (M N : ModuleCat.{0} ℚ) : (splitExt M N).HasClass 0 := by
  refine ⟨splitExtSplitting M N, Extension.Splitting.δ_mem_cycles _, ?_⟩
  rw [Submodule.Quotient.mk_eq_zero]
  have h : (splitExtSplitting M N).δ = 0 := by
    change (0 : (N ⟶ M ⊞ N) →ₗ[ℚ] (N ⟶ M ⊞ N)) biprod.inr ≫ biprod.fst = 0
    rw [LinearMap.zero_apply, Limits.zero_comp]
  refine Submodule.mem_comap.2 ?_
  change (splitExtSplitting M N).δ ∈ boundaries 1 N M
  rw [h]
  exact zero_mem _

end SplitExtension

instance : Preadditive (Discrete PEmpty.{1}) where
  homGroup X := X.as.elim
  add_comp X := X.as.elim
  comp_add X := X.as.elim

instance : Linear ℚ (Discrete PEmpty.{1}) where
  homModule X := X.as.elim
  smul_comp X := X.as.elim
  comp_smul X := X.as.elim

instance emptyDG : DGCategory ℚ (Discrete PEmpty.{1}) where
  homDeg X := X.as.elim
  isInternal X := X.as.elim
  id_mem X := X.as.elim
  comp_mem := fun {X} => X.as.elim
  d X := X.as.elim
  d_mem := fun {X} => X.as.elim
  d_d := fun {X} => X.as.elim
  d_id X := X.as.elim
  d_comp := fun {X} => X.as.elim

/-- The functor from the empty d.g.c.. -/
def emptyFunctor : DGFunctor ℚ (Discrete PEmpty.{1}) (SingleObj ℚ) where
  toFunctor := Functor.empty _
  map_add := fun {X} => X.as.elim
  map_smul := fun {X} => X.as.elim
  map_mem := fun {X} => X.as.elim
  map_d := fun {X} => X.as.elim

/-- Non-instance: the functor from the empty d.g.c. is quasi-fully-faithful but not a
quasi-equivalence (it misses the object of `ℚ`). -/
theorem emptyFunctor_qff_not_quasiEquivalence :
    emptyFunctor.QuasiFullyFaithful ∧ ¬ emptyFunctor.IsQuasiEquivalence :=
  ⟨fun _ X => X.as.elim, fun ⟨_, h⟩ => (h (SingleObj.star ℚ)).elim fun X _ => X.as.elim⟩

/-- Degenerate: the empty d.g.c. is complete. -/
theorem empty_isComplete : IsComplete ℚ (Discrete PEmpty.{1}) := fun M => M.as.elim

end CategoryTheory
