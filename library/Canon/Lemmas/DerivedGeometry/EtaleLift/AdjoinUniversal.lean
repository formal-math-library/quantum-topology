import Canon.Lemmas.DerivedGeometry.AnimatedDG.OrderedMonomial
import Canon.Lemmas.DerivedGeometry.EtaleLift.CellHomology
import Mathlib.Algebra.MonoidAlgebra.Lift

/-!
# The universal properties of adjoining variables and odd generators

Over a `ℚ`-algebra a map out of `B[y]`, with `d y = F`, is a map out of `B` and a value of `y`
with the right differential, and a map out of `B[x]` is a map out of `B` and cycles of degree zero.

## Main results

* `CommDGAlgCat.exists_desc_adjoinOdd`, `CommDGAlgCat.adjoinOdd_hom_ext`.
* `CommDGAlgCat.exists_desc_adjoinVariables`, `CommDGAlgCat.adjoinVariables_hom_ext`.
* `CommDGAlgCat.exists_oddCells`: the universal property of attaching a list of generators.
-/

universe u

open CategoryTheory AddMonoidAlgebra

namespace CommDGAlgCat

variable {k : Type u} [CommRing k] {A B T : CommDGAlgCat.{u} k}

section Odd

variable (F : zeroCycles B)

/-- Every element of `B[y]` is `a + a' y`. -/
theorem adjoinOdd_eq (z : (adjoinOdd F).obj.carrier) :
    z = (toAdjoinOdd F).hom.toAlgHom (show OddExtension B from z).fst +
      (toAdjoinOdd F).hom.toAlgHom (show OddExtension B from z).snd * oddGenerator F := by
  refine OddExtension.ext (B := B) ?_ ?_
  · show (show OddExtension B from z).fst =
      ((⟨_, 0⟩ : OddExtension B) + (⟨_, 0⟩ : OddExtension B) * ⟨0, 1⟩).fst
    simp
  · show (show OddExtension B from z).snd =
      ((⟨_, 0⟩ : OddExtension B) + (⟨_, 0⟩ : OddExtension B) * ⟨0, 1⟩).snd
    simp

/-- A map out of `B[y]` is known on `B` and on `y`. -/
theorem adjoinOdd_hom_ext {h h' : adjoinOdd F ⟶ T}
    (h₁ : toAdjoinOdd F ≫ h = toAdjoinOdd F ≫ h')
    (h₂ : h.hom.toAlgHom (oddGenerator F) = h'.hom.toAlgHom (oddGenerator F)) : h = h' := by
  refine ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun z => ?_))
  have e : ∀ a, h.hom.toAlgHom ((toAdjoinOdd F).hom.toAlgHom a) =
      h'.hom.toAlgHom ((toAdjoinOdd F).hom.toAlgHom a) := fun a =>
    congrArg (fun t : B ⟶ T => t.hom.toAlgHom a) h₁
  rw [adjoinOdd_eq F z, map_add, map_add, map_mul, map_mul, e, e, h₂]

/-- An element of degree one commutes with the image of an element up to the sign of its degree. -/
theorem odd_mul_map (g : B ⟶ T) {b : T.obj.carrier} (hb : b ∈ T.obj.deg 1) (a : B.obj.carrier) :
    b * g.hom.toAlgHom a = g.hom.toAlgHom (degreeSign B a) * b := by
  induction a using DirectSum.Decomposition.inductionOn B.obj.deg with
  | zero => simp
  | add a a' ha ha' => rw [map_add, mul_add, ha, ha', map_add, map_add, add_mul]
  | @homogeneous i a =>
    rw [T.property hb (g.hom.map_mem a.2), one_mul, degreeSign_apply a.2, map_zsmul,
      smul_mul_assoc]

/-- The image of an element times an element of degree one: the Leibniz rule. -/
theorem d_map_mul (g : B ⟶ T) (b : T.obj.carrier) (a : B.obj.carrier) :
    T.obj.d (g.hom.toAlgHom a * b) =
      g.hom.toAlgHom (B.obj.d a) * b + g.hom.toAlgHom (degreeSign B a) * T.obj.d b := by
  induction a using DirectSum.Decomposition.inductionOn B.obj.deg with
  | zero => simp
  | add a a' ha ha' =>
    rw [map_add, add_mul, map_add, ha, ha', map_add, map_add, map_add, map_add, add_mul, add_mul]
    abel
  | @homogeneous i a =>
    rw [T.obj.d_mul b (g.hom.map_mem a.2), ← g.hom.map_d, degreeSign_apply a.2, map_zsmul,
      smul_mul_assoc]

/-- **A value of `y` with the right differential extends a map to `B[y]`.** -/
theorem exists_desc_adjoinOdd [Algebra ℚ k] (g : B ⟶ T) (b : T.obj.deg 1)
    (hb : T.obj.d b.1 = g.hom.toAlgHom F.1) :
    ∃ h : adjoinOdd F ⟶ T, toAdjoinOdd F ≫ h = g ∧ h.hom.toAlgHom (oddGenerator F) = b.1 := by
  have hbb : b.1 * b.1 = 0 :=
    DerivedGeometry.mul_self_eq_zero_of_odd (a := 1) odd_one b.2
  let φ : OddExtension B →ₗ[k] T.obj.carrier :=
    g.hom.toAlgHom.toLinearMap ∘ₗ OddExtension.fstHom +
      LinearMap.mulRight k b.1 ∘ₗ g.hom.toAlgHom.toLinearMap ∘ₗ OddExtension.sndHom
  have hφ : ∀ z : OddExtension B,
      φ z = g.hom.toAlgHom z.fst + g.hom.toAlgHom z.snd * b.1 := fun z => rfl
  have hone : φ 1 = 1 := by simp [hφ]
  have hmul : ∀ x y : OddExtension B, φ (x * y) = φ x * φ y := fun x y => by
    have h₁ := odd_mul_map g b.2
    have h₂ : ∀ a, b.1 * (g.hom.toAlgHom a * b.1) = 0 := fun a => by
      rw [← mul_assoc, h₁, mul_assoc, hbb, mul_zero]
    simp only [hφ, OddExtension.mul_fst, OddExtension.mul_snd, map_add, map_mul, add_mul, mul_add,
      mul_assoc, h₁, h₂, mul_zero, add_zero]
    abel
  refine ⟨ObjectProperty.homMk
    { toAlgHom := AlgHom.ofLinearMap φ hone hmul
      map_mem := fun {n} {z} hz => ?_
      map_d := fun z => ?_ }, ?_, ?_⟩
  · change OddExtension B at z
    obtain ⟨h₁, h₂⟩ := OddExtension.mem_deg.1 hz
    show φ z ∈ T.obj.deg n
    rw [hφ]
    refine add_mem (g.hom.map_mem h₁) ?_
    rw [show n = n - 1 + 1 by ring]
    exact SetLike.mul_mem_graded (g.hom.map_mem h₂) b.2
  · change OddExtension B at z
    show φ (OddExtension.d F z) = T.obj.d (φ z)
    rw [hφ, hφ, map_add (T.obj.d), d_map_mul, ← g.hom.map_d, OddExtension.d_fst,
      OddExtension.d_snd, map_add, map_mul, hb]
    abel
  · refine ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun a => ?_))
    show φ ⟨a, 0⟩ = g.hom.toAlgHom a
    simp [hφ]
  · show φ ⟨0, 1⟩ = b.1
    simp [hφ]

end Odd

section Variables

variable {σ : Type}

/-- A map out of `B[x]` is known on `B` and on the variables. -/
theorem adjoinVariables_hom_ext {h h' : adjoinVariables B σ ⟶ T}
    (h₁ : toAdjoinVariables B σ ≫ h = toAdjoinVariables B σ ≫ h')
    (h₂ : ∀ i, zeroCyclesMap h (adjoinedVariable B σ i) =
      zeroCyclesMap h' (adjoinedVariable B σ i)) : h = h' := by
  have hp : ((zeroCyclesMap h).toRingHom.comp (polynomialCycle B σ)) =
      (zeroCyclesMap h').toRingHom.comp (polynomialCycle B σ) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) fun i => ?_
    · simp only [RingHom.comp_apply, polynomialCycle, MvPolynomial.eval₂Hom_C]
      exact Subtype.ext (congrArg (fun t : B ⟶ T => t.hom.toAlgHom c.1) h₁)
    · simp only [RingHom.comp_apply, polynomialCycle, MvPolynomial.eval₂Hom_X']
      exact h₂ i
  refine ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun z => ?_))
  change VariableExtension B σ at z
  induction z using AddMonoidAlgebra.induction_linear with
  | zero => exact (map_zero h.hom.toAlgHom).trans (map_zero h'.hom.toAlgHom).symm
  | add p q hp hq =>
    exact (map_add h.hom.toAlgHom p q).trans ((congrArg₂ (· + ·) hp hq).trans
      (map_add h'.hom.toAlgHom p q).symm)
  | single e c =>
    have he : (single e c : VariableExtension B σ) = @HMul.hMul (VariableExtension B σ)
        (VariableExtension B σ) (VariableExtension B σ) _
        (single 0 c) (polynomialCycle B σ (MvPolynomial.monomial e 1)).1 := by
      refine Eq.trans ?_ (congrArg (fun t : VariableExtension B σ => single 0 c * t)
        (polynomialCycle_monomial B σ e 1).symm)
      rw [AddMonoidAlgebra.single_mul_single, zero_add, show ((1 : zeroCycles B).1) = 1 from rfl,
        mul_one]
    rw [he]
    refine (map_mul h.hom.toAlgHom _ _).trans (Eq.trans ?_ (map_mul h'.hom.toAlgHom _ _).symm)
    exact congrArg₂ (· * ·) (congrArg (fun t : B ⟶ T => t.hom.toAlgHom c) h₁)
      (congrArg Subtype.val (RingHom.congr_fun hp _))

/-- **Cycles of degree zero extend a map to `B[x]`.** -/
theorem exists_desc_adjoinVariables (g : B ⟶ T) (a : σ → zeroCycles T) :
    ∃ h : adjoinVariables B σ ⟶ T, toAdjoinVariables B σ ≫ h = g ∧
      ∀ i, zeroCyclesMap h (adjoinedVariable B σ i) = a i := by
  let m : Multiplicative (σ →₀ ℕ) →* T.obj.carrier :=
    { toFun := fun e => (MvPolynomial.aeval a (MvPolynomial.monomial e.toAdd (1 : k))).1
      map_one' := by
        show (MvPolynomial.aeval a (MvPolynomial.monomial (0 : σ →₀ ℕ) (1 : k))).1 = 1
        simp
      map_mul' := fun e e' => by
        show (MvPolynomial.aeval a (MvPolynomial.monomial (e.toAdd + e'.toAdd) (1 : k))).1 = _
        rw [← Subalgebra.coe_mul, ← map_mul, MvPolynomial.monomial_mul, one_mul] }
  let φ : VariableExtension B σ →ₐ[k] T.obj.carrier :=
    AddMonoidAlgebra.liftNCAlgHom g.hom.toAlgHom m fun x e =>
      (mul_comm_of_deg_zero (MvPolynomial.aeval a (MvPolynomial.monomial e.toAdd (1 : k))).2.1 _).symm
  have hφ : ∀ (e : σ →₀ ℕ) (c : B.obj.carrier), φ (single e c) =
      g.hom.toAlgHom c * (MvPolynomial.aeval a (MvPolynomial.monomial e (1 : k))).1 := fun e c =>
    AddMonoidAlgebra.liftNC_single (g.hom.toAlgHom : B.obj.carrier →+ T.obj.carrier) m e c
  refine ⟨ObjectProperty.homMk
    { toAlgHom := φ
      map_mem := fun {n} {z} hz => ?_
      map_d := fun z => ?_ }, ?_, ?_⟩
  · refine VariableExtension.deg_induction (P := fun z => φ z ∈ T.obj.deg n) hz
      (by rw [map_zero]; exact zero_mem _) (fun p q hp hq => by rw [map_add]; exact add_mem hp hq)
      fun e c hc => ?_
    rw [hφ, ← add_zero n]
    exact SetLike.mul_mem_graded (g.hom.map_mem hc)
      (MvPolynomial.aeval a (MvPolynomial.monomial e (1 : k))).2.1
  · show φ (VariableExtension.d B σ z) = T.obj.d (φ z)
    change VariableExtension B σ at z
    induction z using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
    | single e c =>
      rw [VariableExtension.d_single, hφ, hφ, d_map_mul, (MvPolynomial.aeval a _).2.2, mul_zero,
        add_zero]
  · refine ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun c => ?_))
    show φ (single 0 c) = g.hom.toAlgHom c
    rw [hφ, ← MvPolynomial.C_apply, map_one, map_one, OneMemClass.coe_one, mul_one]
  · intro i
    refine Subtype.ext ?_
    show φ (single (Finsupp.single i 1) 1) = (a i).1
    rw [hφ, map_one, one_mul, show MvPolynomial.monomial (Finsupp.single i 1) (1 : k) =
      MvPolynomial.X i from rfl, MvPolynomial.aeval_X]

end Variables

/-- **The universal property of attaching generators along a list.** -/
theorem exists_oddCells [Algebra ℚ k] (l : List (zeroCycles A)) (f : A ⟶ B) :
    ∃ (ι : B ⟶ (adjoinAlong l f).1) (Y : Fin l.length → (adjoinAlong l f).1.obj.deg 1),
      f ≫ ι = (adjoinAlong l f).2 ∧
      (∀ i, (adjoinAlong l f).1.obj.d (Y i).1 = (adjoinAlong l f).2.hom.toAlgHom (l.get i).1) ∧
      (∀ {T : CommDGAlgCat.{u} k} (g : B ⟶ T) (b : Fin l.length → T.obj.deg 1),
        (∀ i, T.obj.d (b i).1 = (f ≫ g).hom.toAlgHom (l.get i).1) →
          ∃ h : (adjoinAlong l f).1 ⟶ T, ι ≫ h = g ∧ ∀ i, h.hom.toAlgHom (Y i).1 = (b i).1) ∧
      ∀ {T : CommDGAlgCat.{u} k} {h h' : (adjoinAlong l f).1 ⟶ T}, ι ≫ h = ι ≫ h' →
        (∀ i, h.hom.toAlgHom (Y i).1 = h'.hom.toAlgHom (Y i).1) → h = h' := by
  induction l generalizing B with
  | nil =>
    exact ⟨𝟙 B, fun i => i.elim0, Category.comp_id f, fun i => i.elim0,
      fun g b _ => ⟨g, Category.id_comp g, fun i => i.elim0⟩,
      fun h _ => (Category.id_comp _).symm.trans (h.trans (Category.id_comp _))⟩
  | cons F l ih =>
    set f' := f ≫ toAdjoinOdd (zeroCyclesMap f F)
    obtain ⟨ι, Y, hι, hY, hdesc, hext⟩ := ih f'
    refine ⟨toAdjoinOdd (zeroCyclesMap f F) ≫ ι,
      Fin.cons ⟨ι.hom.toAlgHom (oddGenerator (zeroCyclesMap f F)),
        ι.hom.map_mem (oddGenerator_mem _)⟩ Y,
      (Category.assoc _ _ _).symm.trans hι, ?_, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero =>
        show (adjoinAlong l f').1.obj.d (ι.hom.toAlgHom (oddGenerator _)) = _
        rw [← ι.hom.map_d, d_oddGenerator]
        exact congrArg (fun t : A ⟶ _ => t.hom.toAlgHom F.1) hι
      | succ i => exact hY i
    · intro T g b hb
      obtain ⟨g', hg', hgy⟩ := exists_desc_adjoinOdd (zeroCyclesMap f F) g (b 0) (hb 0)
      obtain ⟨h, hh, hhY⟩ := hdesc g' (fun i => b i.succ) fun i => (hb i.succ).trans (by
        rw [show f' ≫ g' = f ≫ g by rw [Category.assoc, hg']]
        rfl)
      refine ⟨h, (Category.assoc _ _ _).trans ((congrArg _ hh).trans hg'), fun i => ?_⟩
      cases i using Fin.cases with
      | zero =>
        show h.hom.toAlgHom (ι.hom.toAlgHom _) = _
        rw [← hgy, ← hh]
        rfl
      | succ i => exact hhY i
    · intro T h h' h₁ h₂
      refine hext (adjoinOdd_hom_ext _ ?_ (h₂ 0)) fun i => h₂ i.succ
      exact (Category.assoc _ _ _).symm.trans (h₁.trans (Category.assoc _ _ _))

end CommDGAlgCat
