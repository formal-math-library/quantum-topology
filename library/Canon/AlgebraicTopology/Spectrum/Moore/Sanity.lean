import Canon.AlgebraicTopology.Spectrum.Moore
import Mathlib.Algebra.DirectSum.Basic
import Mathlib.Algebra.Group.PUnit
import Mathlib.CategoryTheory.HomCongr
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic

universe w v u

open CategoryTheory Limits MonoidalCategory Opposite

namespace CategoryTheory.Pretriangulated.Sanity

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]

section RatModInt

variable {H : EilenbergMacLaneObject C ℚ} (M : RatModIntMooreSpectrum C H)

/-- Characterisation: if `π_0 𝕊 = ℤ · 1`, the kernel of `π_0 HQ = ℚ → π_0(SQ/Z)` is exactly
`ℤ ⊆ ℚ`, so `ℚ/ℤ` injects into `π_0(SQ/Z)`. -/
theorem ratModInt_quot_eq_zero_iff (hπ : ∀ g : 𝟙_ C ⟶ 𝟙_ C, ∃ n : ℤ, g = n • 𝟙 (𝟙_ C))
    (x : ℚ) : H.homotopyZero.symm x ≫ M.quot = 0 ↔ ∃ n : ℤ, x = n := by
  have hT := M.distinguished
  have hn (n : ℤ) : H.homotopyZero.symm (n : ℚ) = n • H.unit := by
    rw [EilenbergMacLaneObject.unit, ← map_zsmul H.homotopyZero.symm n 1, zsmul_one]
  constructor
  · intro h
    obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ _ hT (H.homotopyZero.symm x) h
    obtain ⟨n, rfl⟩ := hπ g
    refine ⟨n, H.homotopyZero.symm.injective ?_⟩
    rw [hg, hn]
    show (n • 𝟙 (𝟙_ C)) ≫ H.unit = n • H.unit
    rw [Preadditive.zsmul_comp, Category.id_comp]
  · rintro ⟨n, rfl⟩
    have h0 : H.unit ≫ M.quot = 0 := comp_distTriang_mor_zero₁₂ _ hT
    rw [hn, Preadditive.zsmul_comp, h0, smul_zero]

/-- Characterisation: for `k ≠ 0` the connecting map `δ_* : π_k(SQ/Z) → π_k(𝕊⟦1⟧) = π_{k-1}𝕊`
is injective, as `π_k HQ = 0`. -/
theorem ratModInt_bdry_injective (k : ℤ) (hk : k ≠ 0) (f : (𝟙_ C)⟦k⟧ ⟶ M.obj)
    (hf : f ≫ M.bdry = 0) : f = 0 := by
  obtain ⟨g, rfl⟩ := Triangle.coyoneda_exact₃ _ M.distinguished f hf
  rw [show g = 0 from (H.subsingleton_homotopy k hk).elim g 0]
  exact zero_comp

variable [MonoidalClosed C]

/-- Agreement: maps `Y → X^∧` are maps `SQ/Z ∧ Y → ΣX`, the defining property of the function
spectrum `F(SQ/Z, ΣX)`. -/
theorem profiniteCompletion_homEquiv (X Y : C) :
    Nonempty ((Y ⟶ M.profiniteCompletion.obj X) ≃ (M.obj ⊗ Y ⟶ X⟦(1 : ℤ)⟧)) :=
  ⟨((ihom.adjunction M.obj).homEquiv _ _).symm⟩

/-- Characterisation: the adjoint of the completion map `X → X^∧` is `δ ∧ X` followed by
`S¹ ∧ X ≅ ΣX` (not its negative, not zero). -/
theorem completionMap_adjoint (e : shiftFunctor C (1 : ℤ) ≅ tensorLeft ((𝟙_ C)⟦(1 : ℤ)⟧))
    (X : C) : M.obj ◁ M.completionMap e X ≫ (ihom.ev M.obj).app (X⟦(1 : ℤ)⟧) =
      M.bdry ▷ X ≫ e.inv.app X := by
  rw [← MonoidalClosed.uncurry_eq, RatModIntMooreSpectrum.completionMap,
    MonoidalClosed.uncurry_curry]

/-- Degenerate case: the profinite completion of a zero object is zero. -/
theorem profiniteCompletion_isZero {X : C} (hX : IsZero X) :
    IsZero (M.profiniteCompletion.obj X) := by
  have hX1 : IsZero (X⟦(1 : ℤ)⟧) := (shiftFunctor C (1 : ℤ)).map_isZero hX
  rw [IsZero.iff_id_eq_zero]
  exact ((ihom.adjunction M.obj).homEquiv _ _).symm.injective (hX1.eq_of_tgt _ _)

/-- Characterisation: the completion map `X → X^∧` is natural in `X`. -/
theorem completionMap_naturality (e : shiftFunctor C (1 : ℤ) ≅ tensorLeft ((𝟙_ C)⟦(1 : ℤ)⟧))
    {X Y : C} (f : X ⟶ Y) :
    f ≫ M.completionMap e Y = M.completionMap e X ≫ M.profiniteCompletion.map f := by
  simp only [RatModIntMooreSpectrum.completionMap, Functor.comp_map]
  rw [← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_right]
  congr 1
  simp only [Category.assoc]
  rw [whisker_exchange_assoc]
  congr 1
  exact e.inv.naturality f

end RatModInt

section Telescope

variable [HasCoproductsOfShape ℕ C] {X : C} {d : ℤ}

omit [MonoidalCategory C] in
/-- Degenerate case: the telescope of the zero self-map is a zero object (`1 - 0` is an
isomorphism). -/
theorem selfMapTelescope_isZero_of_zero (T : SelfMapTelescope (0 : X⟦d⟧ ⟶ X)) :
    IsZero T.obj := by
  obtain ⟨δ, hT⟩ := T.isHomotopyColimit
  have hs : sequenceOneSubShift (selfMapTelescopeMap (0 : X⟦d⟧ ⟶ X)) = 𝟙 _ := by
    ext n
    rw [ι_sequenceOneSubShift, selfMapTelescopeMap, Functor.map_zero, comp_zero, zero_comp,
      sub_zero, Category.comp_id]
  refine Triangle.isZero₃_of_isIso₁ _ hT ?_
  show IsIso (sequenceOneSubShift (selfMapTelescopeMap (0 : X⟦d⟧ ⟶ X)))
  rw [hs]
  infer_instance

omit [MonoidalCategory C] in
/-- Characterisation: the maps `X⟦-nd⟧ → v⁻¹X` form a cocone on the sequence:
`Σ^{-(n+1)d} v` followed by the `(n+1)`-st map is the `n`-th map. -/
theorem selfMapTelescope_map_comp_incl {v : X⟦d⟧ ⟶ X} (T : SelfMapTelescope v) (n : ℕ) :
    selfMapTelescopeMap v n ≫ T.incl (n + 1) = T.incl n := by
  obtain ⟨δ, hT⟩ := T.isHomotopyColimit
  have h : sequenceOneSubShift (selfMapTelescopeMap v) ≫ Sigma.desc T.incl = 0 :=
    comp_distTriang_mor_zero₁₂ _ hT
  have h' := congrArg (Sigma.ι (fun n : ℕ => X⟦-((n : ℤ) * d)⟧) n ≫ ·) h
  simp only [comp_zero, ← Category.assoc, ι_sequenceOneSubShift, Preadditive.sub_comp,
    Sigma.ι_desc, sub_eq_zero] at h'
  rw [Category.assoc, Sigma.ι_desc] at h'
  exact h'.symm

/-- Agreement and degenerate case: at `p = 3` the self-map inverted in `v₁⁻¹(S/3)` has degree
`2p - 2 = 4`, and the zero map of that degree, being nilpotent, admits no `v₁⁻¹(S/3)`. -/
theorem v1Telescope_three_zero_isEmpty [Fact (Nat.Prime 3)] (M : MooreSpectrum C 3 1) :
    IsEmpty (M.V1Telescope ⟨1, rfl⟩ (0 : M.obj⟦(4 : ℤ)⟧ ⟶ M.obj)) := by
  refine ⟨fun T => T.iterate_ne_zero 1 ?_⟩
  rw [Functor.ofSequence_map_homOfLE_succ, selfMapTelescopeMap, Functor.map_zero, comp_zero]
  rfl

/-- Characterisation: if `S/p` is
compact (maps out of it commute with `ℕ`-indexed sums), the telescope `v₁⁻¹(S/p)` is not zero.
From `iterate_ne_zero`: were it zero, `1 - shift` would be invertible, and the components of
`ι₀ ≫ (1 - shift)⁻¹`, finitely many of them nonzero, would be the composites of the sequence. -/
theorem v1Telescope_not_isZero {p : ℕ} [Fact p.Prime] (M : MooreSpectrum C p 1) (hp : Odd p)
    (v₁ : M.obj⟦2 * (p : ℤ) - 2⟧ ⟶ M.obj) (T : M.V1Telescope hp v₁)
    [PreservesColimitsOfShape (Discrete ℕ)
      (preadditiveCoyoneda.obj (op (M.obj⟦-(((0 : ℕ) : ℤ) * (2 * (p : ℤ) - 2))⟧)))] :
    ¬ IsZero T.obj := by
  classical
  intro hZ
  obtain ⟨δ, hT⟩ := T.isHomotopyColimit
  have hs : IsIso (sequenceOneSubShift (selfMapTelescopeMap v₁)) :=
    (Triangle.isZero₃_iff_isIso₁ _ hT).1 hZ
  let F : ℕ → C := fun n => M.obj⟦-((n : ℤ) * (2 * (p : ℤ) - 2))⟧
  let f := selfMapTelescopeMap v₁
  let B := DirectSum ℕ fun n => (F 0 ⟶ F n)
  have hc := isColimitOfPreserves
    (preadditiveCoyoneda.obj (op (M.obj⟦-(((0 : ℕ) : ℤ) * (2 * (p : ℤ) - 2))⟧)))
    (colimit.isColimit (Discrete.functor F))
  let cB : Cocone (Discrete.functor F ⋙
      preadditiveCoyoneda.obj (op (M.obj⟦-(((0 : ℕ) : ℤ) * (2 * (p : ℤ) - 2))⟧))) :=
    { pt := AddCommGrpCat.of B
      ι := Discrete.natTrans fun n => AddCommGrpCat.ofHom (DirectSum.of (fun n => F 0 ⟶ F n) n.as) }
  let D : (F 0 ⟶ ∐ F) →+ B := (hc.desc cB).hom
  have hD (n : ℕ) (h : F 0 ⟶ F n) : D (h ≫ Sigma.ι F n) = DirectSum.of _ n h :=
    congrArg (fun φ => φ.hom h) (hc.fac cB ⟨n⟩)
  let L : B →+ B := DirectSum.toAddMonoid fun n =>
    DirectSum.of (fun n => F 0 ⟶ F n) n -
      (DirectSum.of (fun n => F 0 ⟶ F n) (n + 1)).comp (Preadditive.rightComp (F 0) (f n))
  have hDL (x : F 0 ⟶ ∐ F) : D (x ≫ sequenceOneSubShift f) = L (D x) := by
    have e : AddCommGrpCat.ofHom (D.comp (Preadditive.rightComp (F 0) (sequenceOneSubShift f))) =
        AddCommGrpCat.ofHom (L.comp D) := by
      refine hc.hom_ext fun ⟨n⟩ => AddCommGrpCat.ext fun (h : F 0 ⟶ F n) => ?_
      change D ((h ≫ Sigma.ι F n) ≫ sequenceOneSubShift f) = L (D (h ≫ Sigma.ι F n))
      rw [Category.assoc, ι_sequenceOneSubShift, Preadditive.comp_sub, map_sub,
        ← Category.assoc, hD, hD, DirectSum.toAddMonoid_of]
      rfl
    exact congrArg (fun φ => φ.hom x) e
  have hL0 (y : B) : L y 0 = y 0 := by
    induction y using DirectSum.induction_on with
    | zero => rw [map_zero]
    | of k h =>
      rw [DirectSum.toAddMonoid_of, AddMonoidHom.sub_apply, AddMonoidHom.comp_apply,
        DirectSum.sub_apply, DirectSum.of_eq_of_ne _ _ _ (Nat.succ_ne_zero k).symm, sub_zero]
    | add y y' hy hy' => rw [map_add, DirectSum.add_apply, DirectSum.add_apply, hy, hy']
  have hLs (y : B) (n : ℕ) : L y (n + 1) = y (n + 1) - y n ≫ f n := by
    induction y using DirectSum.induction_on with
    | zero => rw [map_zero, DirectSum.zero_apply, DirectSum.zero_apply, zero_comp, sub_zero]
    | of k h =>
      rw [DirectSum.toAddMonoid_of, AddMonoidHom.sub_apply, AddMonoidHom.comp_apply,
        DirectSum.sub_apply]
      congr 1
      by_cases hk : k = n
      · subst hk
        rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
        rfl
      · rw [DirectSum.of_eq_of_ne _ _ _ (fun e => hk (Nat.succ_injective e).symm),
          DirectSum.of_eq_of_ne _ _ _ (Ne.symm hk), zero_comp]
    | add y y' hy hy' =>
      rw [map_add, DirectSum.add_apply, DirectSum.add_apply, DirectSum.add_apply, hy, hy',
        Preadditive.add_comp]
      abel
  let y := D (Sigma.ι F 0 ≫ inv (sequenceOneSubShift f))
  have hy : DirectSum.of (fun n => F 0 ⟶ F n) 0 (𝟙 _) = L y := by
    rw [← hDL, Category.assoc, IsIso.inv_hom_id, Category.comp_id, ← hD, Category.id_comp]
  have hy0 : y 0 = 𝟙 _ := by rw [← hL0, ← hy, DirectSum.of_eq_same]
  have hys (n : ℕ) : y (n + 1) = y n ≫ f n := by
    have e := hLs y n
    rw [← hy, DirectSum.of_eq_of_ne _ _ _ (Nat.succ_ne_zero n)] at e
    exact (sub_eq_zero.1 e.symm)
  have hyn (n : ℕ) : y n = (Functor.ofSequence f).map (homOfLE n.zero_le) := by
    induction n with
    | zero =>
      rw [hy0, show homOfLE (Nat.zero_le 0) = 𝟙 (0 : ℕ) from rfl, CategoryTheory.Functor.map_id]
      rfl
    | succ n ih =>
      rw [hys, ih, show homOfLE (Nat.zero_le (n + 1)) =
          homOfLE (Nat.zero_le n) ≫ homOfLE (Nat.le_add_right n 1) from rfl,
        CategoryTheory.Functor.map_comp, Functor.ofSequence_map_homOfLE_succ]
      rfl
  obtain ⟨N, hN⟩ := Infinite.exists_notMem_finset (DFinsupp.support y)
  exact T.iterate_ne_zero N ((hyn N).symm.trans (DFinsupp.notMem_support_iff.1 hN))

end Telescope

section GeneralizedEilenbergMacLane

variable [HasProductsOfShape ℤ C]

omit [HasZeroObject C] [Pretriangulated C] in
/-- Characterisation: `π_k HV_* ≅ V_k` as groups, for every `k ∈ ℤ`. -/
theorem generalizedEilenbergMacLane_homotopy (V : ℤ → Type w) [∀ n, AddCommGroup (V n)]
    (H : ∀ n, EilenbergMacLaneObject C (V n)) (k : ℤ) :
    Nonempty (((𝟙_ C)⟦k⟧ ⟶ generalizedEilenbergMacLane V H) ≃+ V k) := by
  classical
  let f : ℤ → C := fun n => (H n).obj⟦n⟧
  let e₁ : ((𝟙_ C)⟦k⟧ ⟶ ∏ᶜ f) ≃+ ∀ n, ((𝟙_ C)⟦k⟧ ⟶ f n) :=
    { toFun := fun g n => g ≫ Pi.π f n
      invFun := fun h => Pi.lift h
      left_inv := fun g => Pi.hom_ext _ _ fun n => by simp
      right_inv := fun h => funext fun n => by simp
      map_add' := fun g g' => funext fun n => Preadditive.add_comp _ _ _ _ _ _ }
  have hsub (n : ℤ) (hn : n ≠ k) : Subsingleton ((𝟙_ C)⟦k⟧ ⟶ f n) :=
    have := (H n).subsingleton_homotopy (k - n) (sub_ne_zero.2 hn.symm)
    ((Iso.homCongr ((shiftFunctorAdd' C (k - n) n k (by omega)).app (𝟙_ C)) (Iso.refl _)).trans
      (Functor.FullyFaithful.ofFullyFaithful (shiftFunctor C n)).homEquiv.symm).subsingleton
  let e₂ : (∀ n, ((𝟙_ C)⟦k⟧ ⟶ f n)) ≃+ ((𝟙_ C)⟦k⟧ ⟶ f k) :=
    { toFun := fun h => h k
      invFun := fun g => Pi.single k g
      left_inv := fun h => funext fun n => by
        by_cases hn : n = k
        · subst hn; simp
        · exact (hsub n hn).elim _ _
      right_inv := fun g => by simp
      map_add' := fun _ _ => rfl }
  let e₃ : ((𝟙_ C) ⟶ (H k).obj) ≃+ ((𝟙_ C)⟦k⟧ ⟶ f k) :=
    { toEquiv := (Functor.FullyFaithful.ofFullyFaithful (shiftFunctor C k)).homEquiv
      map_add' := fun a b => (shiftFunctor C k).map_add }
  exact ⟨e₁.trans (e₂.trans (e₃.symm.trans (H k).homotopyZero))⟩

omit [HasZeroObject C] [Pretriangulated C] in
/-- Degenerate case: the generalized Eilenberg–Mac Lane spectrum of the zero graded group has
trivial homotopy groups. -/
theorem generalizedEilenbergMacLane_trivial (H : ∀ _ : ℤ, EilenbergMacLaneObject C PUnit.{w + 1})
    (k : ℤ) :
    Subsingleton ((𝟙_ C)⟦k⟧ ⟶ generalizedEilenbergMacLane (fun _ => PUnit.{w + 1}) H) :=
  let ⟨e⟩ := generalizedEilenbergMacLane_homotopy _ H k
  e.toEquiv.subsingleton

end GeneralizedEilenbergMacLane

end CategoryTheory.Pretriangulated.Sanity

