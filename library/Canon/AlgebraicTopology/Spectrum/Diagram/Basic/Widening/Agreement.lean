import Canon.AlgebraicTopology.Spectrum.Diagram.Basic

open CategoryTheory MonoidalCategory OnePoint

universe u

noncomputable section

namespace CategoryTheory.PermutationCategory

/-- Evaluates the structure bijections of `Σ` and `Fin.append` on the coordinates
`Fin.castAdd _ i`, `Fin.natAdd _ j`. -/
local macro "concat_simp" : tactic => `(tactic| simp only [MonoidalCategoryStruct.tensorObj,
  MonoidalCategoryStruct.tensorUnit, MonoidalCategoryStruct.tensorHom,
  tensor, MonoidalCategoryStruct.associator, MonoidalCategoryStruct.leftUnitor,
  MonoidalCategoryStruct.rightUnitor, Function.comp_apply, Equiv.trans_apply,
  Equiv.sumCongr_apply, Equiv.coe_refl, id_eq, finSumFinEquiv_symm_apply_castAdd,
  finSumFinEquiv_symm_apply_natAdd, Sum.map_inl, Sum.map_inr, finSumFinEquiv_apply_left,
  finSumFinEquiv_apply_right, Equiv.sumAssoc_apply_inl_inl, Equiv.sumAssoc_apply_inl_inr,
  Equiv.sumAssoc_apply_inr, Equiv.sumEmpty_apply_inl, Equiv.emptySum_apply_inr,
  finAddFlip_apply_castAdd, finAddFlip_apply_natAdd, Fin.append_left, Fin.append_right,
  Equiv.symm_apply_apply])

/-- The concatenation of `S_A` is based on the left: `(∗, y) ↦ ∗`. -/
theorem smashPowConcat_base_left {A : Type u} (a₀ : A) (m n : ℕ) (y : smashPow a₀ n) :
    smashPowConcat a₀ m n (Quot.mk _ (.inr PUnit.unit), y) = Quot.mk _ (.inr PUnit.unit) := by
  induction y using Quot.ind
  rfl

/-- The concatenation of `S_A` is based on the right: `(x, ∗) ↦ ∗`. -/
theorem smashPowConcat_base_right {A : Type u} (a₀ : A) (m n : ℕ) (x : smashPow a₀ m) :
    smashPowConcat a₀ m n (x, Quot.mk _ (.inr PUnit.unit)) = Quot.mk _ (.inr PUnit.unit) := by
  induction x using Quot.ind with
  | mk x => rcases x with v | ⟨⟩ <;> rfl

/-- Each map of `S_A` fixes the basepoint `∗` of the smash powers. -/
theorem smashPowFunctor_map_base {A : Type u} [TopologicalSpace A] (a₀ : A)
    {m n : PermutationCategory} (e : m ⟶ n) :
    ((smashPowFunctor a₀).map e).hom (Quot.mk _ (Sum.inr PUnit.unit) : smashPow a₀ m.len) =
      (Quot.mk _ (Sum.inr PUnit.unit) : smashPow a₀ n.len) :=
  rfl

/-- The unit `S⁰ ≅ A^{∧0}` of `S_A` is based: it sends `∞` to `∗`. -/
theorem smashPowUnit_infty {A : Type u} [TopologicalSpace A] (a₀ : A) :
    smashPowUnit a₀ ∞ = Quot.mk _ (.inr PUnit.unit) :=
  rfl

/-- The concatenation of `S_A` is natural for block sums: permuting the two blocks and then
concatenating is concatenating and then acting by the block sum `e ⊗ f`. -/
theorem smashPowConcat_map_tensor {A : Type u} [TopologicalSpace A] (a₀ : A)
    {m m' n n' : PermutationCategory} (e : m ⟶ m') (f : n ⟶ n')
    (x : smashPow a₀ m.len) (y : smashPow a₀ n.len) :
    smashPowConcat a₀ m'.len n'.len
        (((smashPowFunctor a₀).map e).hom x, ((smashPowFunctor a₀).map f).hom y) =
      ((smashPowFunctor a₀).map (e ⊗ₘ f)).hom (smashPowConcat a₀ m.len n.len (x, y)) := by
  induction x using Quot.ind with
  | mk x =>
    induction y using Quot.ind with
    | mk y =>
      rcases x with v | ⟨⟩ <;> rcases y with w | ⟨⟩
      · refine congrArg (fun v => Quot.mk _ (Sum.inl v)) ?_
        refine ((Equiv.comp_symm_eq _ _ _).2 ?_).symm
        funext k
        induction k using Fin.addCases <;> concat_simp
      all_goals rfl

/-- The concatenation of `S_A` is associative, along the associator of `Σ`
(`(l + m) + n = l + (m + n)`). -/
theorem smashPowConcat_assoc {A : Type u} [TopologicalSpace A] (a₀ : A)
    (X Y Z : PermutationCategory) (x : smashPow a₀ X.len) (y : smashPow a₀ Y.len)
    (z : smashPow a₀ Z.len) :
    ((smashPowFunctor a₀).map (α_ X Y Z).hom).hom
        (smashPowConcat a₀ (X.len + Y.len) Z.len (smashPowConcat a₀ X.len Y.len (x, y), z)) =
      smashPowConcat a₀ X.len (Y.len + Z.len) (x, smashPowConcat a₀ Y.len Z.len (y, z)) := by
  induction x using Quot.ind with
  | mk x =>
    induction y using Quot.ind with
    | mk y =>
      induction z using Quot.ind with
      | mk z =>
        rcases x with u | ⟨⟩ <;> rcases y with v | ⟨⟩ <;> rcases z with w | ⟨⟩
        · refine congrArg (fun v => Quot.mk _ (Sum.inl v)) ?_
          refine (Equiv.comp_symm_eq _ _ _).2 ?_
          funext k
          induction k using Fin.addCases with
          | left k =>
            induction k using Fin.addCases <;> concat_simp
          | right k => concat_simp
        all_goals rfl

/-- The concatenation of `S_A` is unital on the left: the non-base point of `S⁰`, through
`smashPowUnit`, concatenated with `y` is `y`, along the left unitor of `Σ` (`0 + n = n`). -/
theorem smashPowConcat_unit_left {A : Type u} [TopologicalSpace A] (a₀ : A)
    (X : PermutationCategory) (y : smashPow a₀ X.len) :
    ((smashPowFunctor a₀).map (λ_ X).hom).hom
        (smashPowConcat a₀ 0 X.len (smashPowUnit a₀ ((0 : Fin 0 → ℝ) : sphere 0), y)) = y := by
  induction y using Quot.ind with
  | mk y =>
    rcases y with w | ⟨⟩
    · refine congrArg (fun v => Quot.mk _ (Sum.inl v)) ?_
      refine (Equiv.comp_symm_eq _ _ _).2 ?_
      funext k
      induction k using Fin.addCases with
      | left k => exact k.elim0
      | right k => concat_simp
    · rfl

/-- The concatenation of `S_A` is unital on the right: `y` concatenated with the non-base point
of `S⁰`, through `smashPowUnit`, is `y`, along the right unitor of `Σ` (`n + 0 = n`). -/
theorem smashPowConcat_unit_right {A : Type u} [TopologicalSpace A] (a₀ : A)
    (X : PermutationCategory) (y : smashPow a₀ X.len) :
    ((smashPowFunctor a₀).map (ρ_ X).hom).hom
        (smashPowConcat a₀ X.len 0 (y, smashPowUnit a₀ ((0 : Fin 0 → ℝ) : sphere 0))) = y := by
  induction y using Quot.ind with
  | mk y =>
    rcases y with w | ⟨⟩
    · refine congrArg (fun v => Quot.mk _ (Sum.inl v)) ?_
      refine (Equiv.comp_symm_eq _ _ _).2 ?_
      funext k
      induction k using Fin.addCases with
      | left k => concat_simp
      | right k => exact k.elim0
    · rfl

/-- The concatenation of `S_A` is symmetric along the shuffle `finAddFlip` (the braiding of
`Σ`): moving the first block past the second turns `x ∧ y` into `y ∧ x`. -/
theorem smashPowConcat_braiding {A : Type u} [TopologicalSpace A] (a₀ : A)
    (X Y : PermutationCategory) (x : smashPow a₀ X.len) (y : smashPow a₀ Y.len) :
    ((smashPowFunctor a₀).map (β_ X Y).hom).hom (smashPowConcat a₀ X.len Y.len (x, y)) =
      smashPowConcat a₀ Y.len X.len (y, x) := by
  induction x using Quot.ind with
  | mk x =>
    induction y using Quot.ind with
    | mk y =>
      rcases x with v | ⟨⟩ <;> rcases y with w | ⟨⟩
      · refine congrArg (fun v => Quot.mk _ (Sum.inl v)) ?_
        refine (Equiv.comp_symm_eq _ _ _).2 ?_
        show Fin.append v w =
          Fin.append w v ∘ (finAddFlip : Fin (X.len + Y.len) ≃ Fin (Y.len + X.len))
        funext k
        induction k using Fin.addCases <;> concat_simp
      all_goals rfl

section SphereSmashPow

variable {X : Type} [TopologicalSpace X]

/-- A tuple of points of `X`, read as a tuple of finite points of `OnePoint X`. -/
def coeTuple {n : ℕ} (w : Fin n → X) : Fin n → OnePoint X := fun i => (w i : OnePoint X)

/-- The point map `(OnePoint X)ⁿ → Sⁿ` along `h : X ≃ₜ ℝ`: a tuple with every coordinate finite
goes to `h ∘ w`, any other tuple to `∞`. -/
def smashPowSphereFun (h : X ≃ₜ ℝ) {n : ℕ} (v : Fin n → OnePoint X) : sphere n :=
  if hv : ∀ i, Option.isSome (v i) = true then
    ((fun i => h (Option.get (v i) (hv i)) : Fin n → ℝ) : sphere n)
  else ∞

/-- On a tuple of finite points the point map is `h ∘ w`. -/
theorem smashPowSphereFun_coe (h : X ≃ₜ ℝ) {n : ℕ} (w : Fin n → X) :
    smashPowSphereFun h (coeTuple w) = ((fun i => h (w i) : Fin n → ℝ) : sphere n) :=
  dif_pos fun _ => rfl

/-- A tuple with a coordinate at `∞` goes to `∞`. -/
theorem smashPowSphereFun_of_infty (h : X ≃ₜ ℝ) {n : ℕ} (v : Fin n → OnePoint X) (i : Fin n)
    (hi : v i = ∞) : smashPowSphereFun h v = ∞ :=
  dif_neg fun hv => Bool.false_ne_true ((congrArg Option.isSome hi).symm.trans (hv i))

omit [TopologicalSpace X] in
/-- A tuple of points of `OnePoint X` has a coordinate at `∞` or is a tuple of finite points. -/
theorem tuple_cases {n : ℕ} (v : Fin n → OnePoint X) :
    (∃ i, v i = ∞) ∨ ∃ w : Fin n → X, v = coeTuple w := by
  by_cases hv : ∀ i, Option.isSome (v i) = true
  · exact Or.inr ⟨fun i => Option.get (v i) (hv i),
      funext fun i => (Option.some_get (hv i)).symm⟩
  · simp only [not_forall] at hv
    obtain ⟨i, hi⟩ := hv
    exact Or.inl ⟨i, Option.not_isSome_iff_eq_none.1 hi⟩

/-- The point map `(OnePoint X)ⁿ → Sⁿ` is continuous (on the product topology). -/
theorem continuous_smashPowSphereFun [LocallyCompactSpace X] [T2Space X] (h : X ≃ₜ ℝ) (n : ℕ) :
    Continuous (smashPowSphereFun h (n := n)) := by
  have hE : Continuous (coeTuple (X := X) (n := n)) :=
    continuous_pi fun i => OnePoint.continuous_coe.comp (continuous_apply i)
  have hEo : IsOpenMap (coeTuple (X := X) (n := n)) :=
    IsOpenMap.piMap (fun _ => OnePoint.isOpenEmbedding_coe.isOpenMap)
      (Filter.eventually_cofinite.2 (Set.toFinite _))
  have hEi : Function.Injective (coeTuple (X := X) (n := n)) := fun w w' hw =>
    funext fun i => OnePoint.coe_injective (congrFun hw i)
  have hΦ : ∀ w : Fin n → X, smashPowSphereFun h (coeTuple w) =
      (((Homeomorph.piCongrRight fun _ : Fin n => h) w : Fin n → ℝ) : sphere n) :=
    fun w => smashPowSphereFun_coe h w
  have hnot : ∀ (v : Fin n → OnePoint X) (i : Fin n), v i = ∞ →
      ∀ s : Set (Fin n → X), v ∉ coeTuple '' s := fun v i hi s ⟨w, _, hw⟩ =>
    OnePoint.coe_ne_infty (w i) ((congrFun hw i).trans hi)
  refine continuous_def.2 fun U hU => ?_
  by_cases hinf : (∞ : sphere n) ∈ U
  · have hK : IsCompact ((↑) ⁻¹' U : Set (Fin n → ℝ))ᶜ :=
      ((OnePoint.isOpen_iff_of_mem' hinf).1 hU).1
    have hc : IsClosed (coeTuple ''
        ((Homeomorph.piCongrRight fun _ : Fin n => h) ⁻¹' ((↑) ⁻¹' U : Set (Fin n → ℝ))ᶜ)) :=
      (((Homeomorph.piCongrRight fun _ : Fin n => h).isCompact_preimage.2 hK).image hE).isClosed
    have heq : smashPowSphereFun h ⁻¹' U = (coeTuple ''
        ((Homeomorph.piCongrRight fun _ : Fin n => h) ⁻¹' ((↑) ⁻¹' U : Set (Fin n → ℝ))ᶜ))ᶜ := by
      ext v
      rcases tuple_cases v with ⟨i, hi⟩ | ⟨w, rfl⟩
      · rw [Set.mem_preimage, smashPowSphereFun_of_infty h v i hi]
        exact iff_of_true hinf (hnot v i hi _)
      · rw [Set.mem_preimage, hΦ, Set.mem_compl_iff, hEi.mem_set_image]
        simp only [Set.mem_preimage, Set.mem_compl_iff, not_not]
    rw [heq]
    exact hc.isOpen_compl
  · have hU' : IsOpen ((↑) ⁻¹' U : Set (Fin n → ℝ)) := (OnePoint.isOpen_iff_of_notMem hinf).1 hU
    have heq : smashPowSphereFun h ⁻¹' U = coeTuple ''
        ((Homeomorph.piCongrRight fun _ : Fin n => h) ⁻¹' ((↑) ⁻¹' U : Set (Fin n → ℝ))) := by
      ext v
      rcases tuple_cases v with ⟨i, hi⟩ | ⟨w, rfl⟩
      · rw [Set.mem_preimage, smashPowSphereFun_of_infty h v i hi]
        exact iff_of_false hinf (hnot v i hi _)
      · rw [Set.mem_preimage, hΦ, hEi.mem_set_image]
        rfl
    rw [heq]
    exact hEo _ (hU'.preimage (Homeomorph.continuous _))

/-- The point map on `(OnePoint X)^{∧n}`: the fat wedge and the added point go to `∞`. -/
def smashPowSphereMap (h : X ≃ₜ ℝ) (n : ℕ) : smashPow (∞ : OnePoint X) n → sphere n :=
  Quot.lift (Sum.elim (smashPowSphereFun h) fun _ => ∞) fun x y hxy => by
    have key : ∀ z : (Fin n → OnePoint X) ⊕ PUnit.{1},
        Sum.elim (fun v => ∃ i, v i = ∞) (fun _ => True) z →
          Sum.elim (smashPowSphereFun h) (fun _ => ∞) z = ∞ := by
      rintro (v | ⟨⟩) hz
      · obtain ⟨i, hi⟩ := hz
        exact smashPowSphereFun_of_infty h v i hi
      · rfl
    exact (key x hxy.1).trans (key y hxy.2).symm

/-- The bijection `(OnePoint X)^{∧n} ≃ Sⁿ` along `h : X ≃ₜ ℝ`, built directly in both
directions. -/
def smashPowSphereEquiv (h : X ≃ₜ ℝ) (n : ℕ) : smashPow (∞ : OnePoint X) n ≃ sphere n where
  toFun := smashPowSphereMap h n
  invFun p := OnePoint.elim p (Quot.mk _ (.inr PUnit.unit)) fun w =>
    Quot.mk _ (.inl (coeTuple fun i => h.symm (w i)))
  left_inv q := by
    induction q using Quot.ind with
    | mk x =>
      rcases x with v | ⟨⟩
      · rcases tuple_cases v with ⟨i, hi⟩ | ⟨w, rfl⟩
        · change OnePoint.elim (smashPowSphereFun h v) _ _ = _
          rw [smashPowSphereFun_of_infty h v i hi]
          exact Quot.sound ⟨trivial, ⟨i, hi⟩⟩
        · change OnePoint.elim (smashPowSphereFun h (coeTuple w)) _ _ = _
          rw [smashPowSphereFun_coe]
          exact congrArg (fun w => Quot.mk _ (Sum.inl (coeTuple w)))
            (funext fun i => h.symm_apply_apply (w i))
      · rfl
  right_inv p := by
    induction p using OnePoint.rec with
    | infty => rfl
    | coe w =>
      change smashPowSphereFun h (coeTuple fun i => h.symm (w i)) = _
      rw [smashPowSphereFun_coe]
      exact congrArg (fun w : Fin n → ℝ => (w : sphere n))
        (funext fun i => h.apply_symm_apply (w i))

/-- The homeomorphism `(OnePoint X)^{∧n} ≃ₜ Sⁿ`: a continuous bijection from a compact space (a
quotient of `((OnePoint X)ⁿ)₊`) onto the Hausdorff space `Sⁿ`. -/
def smashPowSphereHomeo [LocallyCompactSpace X] [T2Space X] (h : X ≃ₜ ℝ) (n : ℕ) :
    smashPow (∞ : OnePoint X) n ≃ₜ sphere n :=
  haveI : CompactSpace (smashPow (∞ : OnePoint X) n) := Quot.compactSpace
  Continuous.homeoOfEquivCompactToT2 (f := smashPowSphereEquiv h n)
    (continuous_quot_lift _ (continuous_sum_dom.2 ⟨continuous_smashPowSphereFun h n,
      continuous_const⟩))

/-- `S_{OnePoint X} ≅ S_Σ` for every homeomorphism `X ≃ₜ ℝ`: the homeomorphisms
`(OnePoint X)^{∧n} ≃ₜ Sⁿ` commute with the permutations. -/
theorem smashPowFunctor_onePoint_iso [LocallyCompactSpace X] [T2Space X] (h : X ≃ₜ ℝ) :
    Nonempty (smashPowFunctor (∞ : OnePoint X) ≅ sphereFunctor) :=
  ⟨NatIso.ofComponents (fun n => TopCat.isoOfHomeo (smashPowSphereHomeo h n.len))
    fun {m n} (e : Fin m.len ≃ Fin n.len) => ConcreteCategory.hom_ext _ _ fun q => by
      induction q using Quot.ind with
      | mk x =>
        rcases x with v | ⟨⟩
        · rcases tuple_cases v with ⟨i, hi⟩ | ⟨w, rfl⟩
          · change smashPowSphereFun h (v ∘ e.symm) =
              (sphereFunctor.map e).hom (smashPowSphereFun h v)
            rw [smashPowSphereFun_of_infty h v i hi,
              smashPowSphereFun_of_infty h (v ∘ e.symm) (e i) (by
                rw [Function.comp_apply, Equiv.symm_apply_apply, hi])]
            rfl
          · change smashPowSphereFun h (coeTuple (w ∘ e.symm)) =
              (sphereFunctor.map e).hom (smashPowSphereFun h (coeTuple w))
            rw [smashPowSphereFun_coe, smashPowSphereFun_coe]
            rfl
        · rfl⟩

/-- `S_{OnePoint ℝ} ≅ S_Σ`. -/
theorem smashPowFunctor_onePoint_real :
    Nonempty (smashPowFunctor (∞ : OnePoint ℝ) ≅ sphereFunctor) :=
  smashPowFunctor_onePoint_iso (Homeomorph.refl ℝ)

/-- `S_{S¹} ≅ S_Σ` with `S¹ = sphere 1 = OnePoint ℝ¹`. -/
theorem smashPowFunctor_sphere_one : Nonempty (smashPowFunctor (∞ : sphere 1) ≅ sphereFunctor) :=
  smashPowFunctor_onePoint_iso (Homeomorph.funUnique (Fin 1) ℝ)

end SphereSmashPow

/-- Each map of `S_Σ` fixes `∞`. -/
theorem sphereFunctor_map_infty {m n : PermutationCategory} (e : m ⟶ n) :
    (sphereFunctor.map e).hom ∞ = ∞ :=
  rfl

end CategoryTheory.PermutationCategory

namespace LinearIsometryEquivCat

/-- Each map of `S_I` fixes `∞`. -/
theorem sphereFunctor_map_infty {V W : LinearIsometryEquivCat.{u}} (e : V ⟶ W) :
    (sphereFunctor.map e).hom ∞ = ∞ :=
  rfl

/-- `S_I` is faithful: an isometry is recovered from its one-point extension. -/
theorem sphereFunctor_faithful : (sphereFunctor.{u}).Faithful where
  map_injective {V W} {_ _} h := LinearIsometryEquiv.ext fun v =>
    OnePoint.coe_injective (congrArg (fun f : sphereFunctor.obj V ⟶ sphereFunctor.obj W =>
      f.hom (v : OnePoint V.carrier)) h)

end LinearIsometryEquivCat

namespace SmashPowModule.Hom

/-- A map of `S_A`-modules commutes with the iterated structure maps `σᵐ`. -/
theorem f_iter {A : Type u} [TopologicalSpace A] {a₀ : A} {X Y : SmashPowModule a₀}
    (φ : SmashPowModule.Hom X Y) (n m : ℕ) (x : X.X n) (a : Fin m → A) :
    φ.f (n + m) (SmashPowModule.iter X.σ n m x a) = SmashPowModule.iter Y.σ n m (φ.f n x) a := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change φ.f (n + m + 1) (X.σ (n + m) (SmashPowModule.iter X.σ n m x (Fin.init a))
      (a (Fin.last m))) = Y.σ (n + m) (SmashPowModule.iter Y.σ n m (φ.f n x) (Fin.init a))
      (a (Fin.last m))
    rw [φ.f_σ, ih]

end SmashPowModule.Hom
