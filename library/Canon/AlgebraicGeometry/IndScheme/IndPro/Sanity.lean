import Canon.AlgebraicGeometry.IndScheme.IndPro

universe u

open CategoryTheory Limits Opposite Polynomial TensorProduct

namespace AlgebraicGeometry

section Spf

open LieAlgebra.FormalLoopAlgebra

variable (k : Type) [Field k]

/-- `t` is nilpotent in `k[t]/(tⁿ⁺¹)`. -/
theorem root_pow_succ_eq_zero (n : ℕ) : AdjoinRoot.root (X ^ (n + 1) : k[X]) ^ (n + 1) = 0 := by
  rw [← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_self]

/-- The pro-algebra `k[[t]] = lim_n k[t]/(tⁿ⁺¹)`, with transition maps `t ↦ t`. -/
noncomputable abbrev proFormalDisc : ProAlgebra k where
  ι := ℕ
  sys :=
    { obj n := CommAlgCat.of k (AdjoinRoot (X ^ (n.unop + 1) : k[X]))
      map f := CommAlgCat.ofHom (truncationHom k (Nat.succ_le_succ (leOfHom f.unop)))
      map_id n := by
        ext1
        exact AdjoinRoot.algHom_ext (by simp [truncationHom])
      map_comp f f' := by
        ext1
        exact AdjoinRoot.algHom_ext (by simp [truncationHom]) }
  isProAlgebraSystem := ⟨inferInstance, ⟨0⟩, fun m n h y => by
    induction y using AdjoinRoot.induction_on with
    | ih p =>
      refine ⟨AdjoinRoot.mk _ p, ?_⟩
      rw [CommAlgCat.hom_ofHom, truncationHom, AdjoinRoot.liftAlgHom_mk, ← AdjoinRoot.aeval_eq,
        aeval_def]
      rfl⟩

/-- The `B`-points of `Spf k[[t]]` are the nilpotent elements of `B`: a point through
`k[t]/(tⁿ⁺¹)` corresponds to the image of `t`. -/
theorem spf_formalDisc (B : CommAlgCat.{0} k) :
    ∃ e : (proFormalDisc k).spf.obj B ≃ {b : B // IsNilpotent b}, ∀ (n : ℕ)
      (φ : (proFormalDisc k).sys.obj (op n) ⟶ B),
      (e ((colimit.ι ((proFormalDisc k).sys.rightOp ⋙ coyoneda) n).app B φ) : B) =
        φ.hom (AdjoinRoot.root (X ^ (n + 1) : k[X])) := by
  let F := (proFormalDisc k).sys.rightOp ⋙ coyoneda
  let G := F ⋙ (evaluation _ (Type)).obj B
  let c : Cocone G :=
    { pt := {b : B // IsNilpotent b}
      ι :=
        { app := fun n => TypeCat.ofHom fun φ =>
            ⟨(φ : (proFormalDisc k).sys.obj (op n) ⟶ B).hom (AdjoinRoot.root (X ^ (n + 1) : k[X])),
              n + 1, by rw [← map_pow, root_pow_succ_eq_zero, map_zero]⟩
          naturality := fun m n f => by
            ext φ
            simp [G, F, truncationHom] } }
  have hsurj : ∀ x : c.pt, ∃ i xi, x = c.ι.app i xi := by
    rintro ⟨b, m, hb⟩
    refine ⟨m, CommAlgCat.ofHom (AdjoinRoot.liftAlgHom _ (Algebra.ofId k B) b ?_), ?_⟩
    · rw [eval₂_X_pow, pow_succ, hb, zero_mul]
    · exact Subtype.ext (by simp [c])
  have hc : IsColimit c := Types.FilteredColimit.isColimitOf G c hsurj fun i j xi xj h => by
    refine ⟨max i j, homOfLE (le_max_left _ _), homOfLE (le_max_right _ _), ?_⟩
    have h' := congrArg Subtype.val h
    simp only [c, TypeCat.ofHom_apply] at h'
    apply CommAlgCat.hom_ext
    exact AdjoinRoot.algHom_ext (by simpa [G, F, truncationHom] using h')
  let e := colimitObjIsoColimitCompEvaluation F B ≪≫
    (colimit.isColimit G).coconePointUniqueUpToIso hc
  refine ⟨e.toEquiv, fun n φ => ?_⟩
  have key : (colimit.ι F n).app B ≫ e.hom = c.ι.app n := by
    simp only [e, Iso.trans_hom, colimitObjIsoColimitCompEvaluation_ι_app_hom_assoc]
    exact (colimit.isColimit G).comp_coconePointUniqueUpToIso_hom hc n
  exact congrArg (fun f => (f φ : c.pt).val) key

end Spf

section SpfConst

variable (k : Type u) [CommRing k]

/-- A commutative algebra `R` as a pro-algebra presented over a point. -/
abbrev constPro (R : CommAlgCat.{u} k) : ProAlgebra k where
  ι := PUnit
  sys := (Functor.const _).obj R
  isProAlgebraSystem := ⟨inferInstance, ⟨PUnit.unit⟩, fun _ _ _ y => ⟨y, rfl⟩⟩

/-- `Spf` of an algebra presented over a point is `Spec R`: its `B`-points are `Hom(R, B)`. -/
theorem spf_constPro (R B : CommAlgCat.{u} k) :
    Nonempty ((constPro k R).spf.obj B ≃ (R ⟶ B)) := by
  have ht : IsTerminal (PUnit.unit : PUnit.{u + 1}) := IsTerminal.ofUniqueHom
    (fun _ => homOfLE (le_of_eq (Subsingleton.elim _ _))) fun _ _ => Subsingleton.elim _ _
  have := isIso_ι_of_isTerminal ht ((constPro k R).sys.rightOp ⋙ coyoneda)
  exact ⟨((asIso (colimit.ι ((constPro k R).sys.rightOp ⋙ coyoneda) PUnit.unit)).app B).symm
    |>.toEquiv⟩

end SpfConst

section IndPro

/-- The identity of a scheme is an affine bundle (of rank `0`). -/
theorem isAffineBundle_id (X : Scheme.{u}) : IsAffineBundle (𝟙 X) := by
  intro x
  refine ⟨⊤, 0, trivial, (asIso (𝔸(ULift.{u} (Fin 0); (⊤ : X.Opens).toScheme) ↘
    (⊤ : X.Opens).toScheme)).symm, ?_⟩
  rw [morphismRestrict_id]
  simp

variable (k : Type u) [Field k]

/-- Over a one-point poset the data are a single smooth variety `M_{λ/λ}`; every smooth
separated `k`-scheme of finite type occurs. -/
theorem exists_indProData_punit (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] :
    ∃ d : IndProData k PUnit.{u + 1},
      (d.tower PUnit.unit).obj (op ⟨PUnit.unit, Set.mem_Ici.2 le_rfl⟩) = X :=
  ⟨{ directed := inferInstance
     tower _ := (Functor.const _).obj X
     smooth _ _ := ‹Smooth X.hom›
     locallyOfFiniteType _ _ := ‹LocallyOfFiniteType X.hom›
     quasiCompact _ _ := ‹QuasiCompact X.hom›
     isSeparated _ _ := ‹IsSeparated X.hom›
     isAffineBundle _ _ _ _ := by simpa using isAffineBundle_id X.left
     j _ := { app := fun _ => 𝟙 X }
     isOpenImmersion _ _ := by exact (inferInstance : IsOpenImmersion (𝟙 X.left))
     j_refl _ _ _ := rfl
     j_trans _ _ _ _ := (Category.comp_id _).symm
     isPullback _ _ _ _ := IsPullback.id_vert (𝟙 X.left) }, rfl⟩

/-- Over a one-point poset, `M̂` is represented by the single variety `M_{λ/λ}`. -/
theorem IndProData.nonempty_indPro_iso_punit (d : IndProData k PUnit.{u + 1}) :
    Nonempty (d.indPro ≅
      yoneda.obj ((d.tower PUnit.unit).obj (op ⟨PUnit.unit, Set.mem_Ici.2 le_rfl⟩))) := by
  have ht : IsTerminal (PUnit.unit : PUnit.{u + 1}) := IsTerminal.ofUniqueHom
    (fun _ => homOfLE (le_of_eq (Subsingleton.elim _ _))) fun _ _ => Subsingleton.elim _ _
  have ht' :
      IsTerminal (⟨PUnit.unit, Set.mem_Ici.2 le_rfl⟩ : Set.Ici (PUnit.unit : PUnit.{u + 1})) :=
    IsTerminal.ofUniqueHom (fun _ => homOfLE (Subtype.coe_le_coe.mp (le_of_eq
      (Subsingleton.elim _ _)))) fun _ _ => Subsingleton.elim _ _
  have := isIso_ι_of_isTerminal ht d.indSystem
  exact ⟨(asIso (colimit.ι d.indSystem PUnit.unit)).symm ≪≫
    (limit.isLimit _).conePointUniqueUpToIso
      (limitOfDiagramInitial ht'.op (d.tower PUnit.unit ⋙ yoneda))⟩

/-- Every `S`-point of `M̂` comes from a point of some `M̂_α` (`M̂` is the union of the `M̂_α`). -/
theorem IndProData.exists_proLimit_point {D : Type u} [PartialOrder D] (d : IndProData k D)
    (S : (Over (Spec (CommRingCat.of k)))ᵒᵖ) (x : d.indPro.obj S) :
    ∃ (α : D) (y : (d.proLimit α).obj S), (colimit.ι d.indSystem α).app S y = x := by
  obtain ⟨α, y, hy⟩ :=
    Types.jointly_surjective' ((colimitObjIsoColimitCompEvaluation d.indSystem S).hom x)
  refine ⟨α, y, (colimitObjIsoColimitCompEvaluation d.indSystem S).toEquiv.injective ?_⟩
  have h := congrArg (fun f => f y) (colimitObjIsoColimitCompEvaluation_ι_app_hom d.indSystem α S)
  exact h.trans hy

/-- The map `M̂_α → M̂_α` induced by `j_{α,α} = id` is the identity. -/
theorem IndProData.proLimitMap_refl {D : Type u} [PartialOrder D] (d : IndProData k D) (α : D) :
    d.proLimitMap (le_refl α) = 𝟙 _ := by
  refine limit.hom_ext fun μ => ?_
  rw [IndProData.proLimitMap, limit.lift_π, Category.id_comp]
  dsimp only
  erw [d.j_refl, CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

/-- The imbedding `M̂_α → M̂_β` (`α ≤ β`) is a monomorphism of presheaves. -/
theorem IndProData.mono_proLimitMap {D : Type u} [PartialOrder D] (d : IndProData k D)
    {α β : D} (h : α ≤ β) : Mono (d.proLimitMap h) := by
  have := d.directed
  constructor
  intro Z a b hab
  refine limit.hom_ext fun μ => ?_
  obtain ⟨ν, hμν, hβν⟩ := directed_of (· ≤ ·) μ.unop.1 β
  let ν' : (Set.Ici β)ᵒᵖ := op ⟨ν, hβν⟩
  have hν : (iciRestrict h).obj ν' ⟶ μ := (homOfLE (show μ.unop ≤ _ from hμν)).op
  rw [← limit.w _ hν, ← Category.assoc, ← Category.assoc]
  congr 1
  have key := congrArg (· ≫ limit.π _ ν') hab
  simp only [Category.assoc, IndProData.proLimitMap, limit.lift_π] at key
  have := d.isOpenImmersion h ν'
  have : Mono ((d.j h).app ν') := Over.mono_of_mono_left _
  simpa only [← Category.assoc, cancel_mono] using key

end IndPro

section Currents

open LieAlgebra.FormalLoopAlgebra

variable (k : Type u) [Field k] (g : Type u) [AddCommGroup g] [Module k g]

/-- `𝔤* ⊗ k[[t]]/(tᴺ)` has dimension `N · dim 𝔤`. -/
theorem finrank_dualTruncationSystem [FiniteDimensional k g] (N : ℕ) :
    Module.finrank k ((dualTruncationSystem k g).obj (op N)) = N * Module.finrank k g := by
  show Module.finrank k (Module.Dual k g ⊗[k] AdjoinRoot (X ^ N : k[X])) = _
  rw [Module.finrank_tensorProduct, Subspace.dual_finrank_eq,
    (AdjoinRoot.powerBasis' (monic_X_pow N)).finrank]
  show Module.finrank k g * (X ^ N : k[X]).natDegree = _
  rw [natDegree_X_pow, mul_comm]

/-- Algebra maps out of `Fun 𝔤*[[t]]` are the compatible families of algebra maps out of the
`Fun(𝔤* ⊗ k[[t]]/(tᴺ))` (it is their direct limit). -/
theorem existsUnique_funDualCurrents_desc
    (c : Cocone ((dualTruncationSystem k g).rightOp ⋙ ModuleCat.polynomialFunctions k)) :
    ∃! f : funDualCurrents k g ⟶ c.pt, ∀ N,
      colimit.ι ((dualTruncationSystem k g).rightOp ⋙ ModuleCat.polynomialFunctions k) N ≫ f =
        c.ι.app N :=
  ⟨colimit.desc _ c, fun N => colimit.ι_desc c N,
    fun _ hf => colimit.hom_ext fun N => (hf N).trans (colimit.ι_desc c N).symm⟩

/-- The functional `φ ⊗ a ↦ φ(1) · a(0)` on `k* ⊗ k[t]/(t)`. -/
noncomputable def evalOneZero : Module.Dual k (Module.Dual k k ⊗[k] AdjoinRoot (X ^ 1 : k[X])) :=
  TensorProduct.lid k k ∘ₗ TensorProduct.map (LinearMap.applyₗ (1 : k))
    (AdjoinRoot.liftAlgHom (X ^ 1 : k[X]) (Algebra.ofId k k) 0 (by simp)).toLinearMap

/-- For `𝔤 = k`, `Fun 𝔤*[[t]]` is not just the constants: the coordinate `evalOneZero` of
`Fun(k* ⊗ k[t]/(t))` is sent to `X` by the compatible family `Fun(k* ⊗ k[t]/(tᴺ)) → k[X]`,
`φ ↦ φ(id ⊗ 1) · X`. -/
theorem algebraMap_funDualCurrents_not_surjective :
    ¬ Function.Surjective (algebraMap k (funDualCurrents k k)) := by
  let F := (dualTruncationSystem k k).rightOp ⋙ ModuleCat.polynomialFunctions k
  let v (N : ℕ) : Module.Dual k k ⊗[k] AdjoinRoot (X ^ N : k[X]) := LinearMap.id ⊗ₜ 1
  let e (N : ℕ) :
      SymmetricAlgebra k (Module.Dual k (Module.Dual k k ⊗[k] AdjoinRoot (X ^ N : k[X]))) →ₐ[k]
        k[X] := SymmetricAlgebra.lift ((LinearMap.applyₗ (v N)).smulRight (X : k[X]))
  have key (N M : ℕ) (h : N ≤ M) (φ : Module.Dual k (Module.Dual k k ⊗[k] AdjoinRoot (X ^ N))) :
      e M (SymmetricAlgebra.lift (SymmetricAlgebra.ι k _ ∘ₗ
        ((truncationHom k h).toLinearMap.lTensor (Module.Dual k k)).dualMap)
          (SymmetricAlgebra.ι k _ φ)) = e N (SymmetricAlgebra.ι k _ φ) := by
    simp only [e, v, SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply,
      LinearMap.dualMap_apply, LinearMap.smulRight_apply, LinearMap.applyₗ_apply_apply,
      LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, map_one]
  let c : Cocone F :=
    { pt := CommAlgCat.of k k[X]
      ι :=
        { app := fun N => CommAlgCat.ofHom (e N)
          naturality := fun N M f => CommAlgCat.hom_ext
            (SymmetricAlgebra.algHom_ext (LinearMap.ext fun φ => key N M (leOfHom f) φ)) } }
  intro hs
  obtain ⟨r, hr⟩ := hs (colimit.ι F 1 |>.hom (SymmetricAlgebra.ι k _ (evalOneZero k)))
  have h1 : (colimit.desc F c).hom (algebraMap k _ r) = algebraMap k k[X] r :=
    (colimit.desc F c).hom.commutes r
  have h2 := congrArg (fun f => f.hom (SymmetricAlgebra.ι k _ (evalOneZero k)))
    (colimit.ι_desc c 1)
  simp only [CommAlgCat.hom_comp] at h2
  erw [hr, h2] at h1
  have h3 : e 1 (SymmetricAlgebra.ι k _ (evalOneZero k)) = X := by
    simp only [evalOneZero, Algebra.ofId_self, SymmetricAlgebra.lift_ι_apply,
      LinearMap.coe_smulRight, LinearMap.applyₗ_apply_apply, LinearMap.coe_comp,
      LinearEquiv.coe_coe, Function.comp_apply, map_tmul, LinearMap.id_coe, id_eq,
      AlgHom.toLinearMap_apply, map_one, lid_tmul, smul_eq_mul, mul_one, one_smul, e, v]
  exact X_ne_C r (h3.symm.trans h1)

end Currents

section LoopFunctions

variable (k : Type u) [CommRing k] (A : Type u)

/-- The coordinate `y_{a,n}` as a family over the truncations (`0` where `n < N`). -/
noncomputable def loopCoordinate (a : A) (n : ℤ) : ∀ N : ℤ, AffineSpace.loopCoordinateRing k A N :=
  fun N => if h : N ≤ n then MvPolynomial.X (a, ⟨n, h⟩) else 0

/-- The coordinate `y_{a,n}` is a function on `LU`. -/
theorem loopCoordinate_mem (a : A) (n : ℤ) :
    loopCoordinate k A a n ∈ AffineSpace.loopFunctions k A := by
  intro N M hNM
  by_cases h1 : N ≤ n
  · by_cases h2 : M ≤ n <;> simp [loopCoordinate, AffineSpace.loopTruncation, h1, h2]
  · have h2 : ¬ M ≤ n := fun h2 => h1 (hNM.trans h2)
    simp [loopCoordinate, h1, h2]

/-- The inverse-limit topology on `Fun LU`: the kernel of each projection to
`k[y_{a,n}]_{n ≥ N}` is open, and (for `A` nonempty) `{0}` is not open, since `y_{a,N-1}` lies in
the kernel of the `N`-th projection. -/
theorem loopFunctions_isOpen_ker_and_not_isOpen_zero [Nontrivial k] (a : A) :
    (∀ N : ℤ, IsOpen {x : AffineSpace.loopFunctions k A | x.1 N = 0}) ∧
      ¬ IsOpen ({0} : Set (AffineSpace.loopFunctions k A)) := by
  let π (N : ℤ) (x : AffineSpace.loopFunctions k A) : AffineSpace.loopCoordinateRing k A N :=
    x.1 N
  have hnhds : nhds (0 : AffineSpace.loopFunctions k A) =
      ⨅ N : ℤ, Filter.comap (π N) (pure 0) := by
    rw [nhds_iInf]
    refine iInf_congr fun N => ?_
    let _ : TopologicalSpace (AffineSpace.loopCoordinateRing k A N) := ⊥
    have : DiscreteTopology (AffineSpace.loopCoordinateRing k A N) := ⟨rfl⟩
    rw [nhds_induced, nhds_discrete]
    rfl
  refine ⟨fun N => ?_, fun h => ?_⟩
  · unfold AffineSpace.instTopologicalSpaceSubtypeForallLoopCoordinateRingMemSubalgebraLoopFunctions
    refine (TopologicalSpace.le_def.mp (iInf_le _ N)) _ ?_
    let _ : TopologicalSpace (AffineSpace.loopCoordinateRing k A N) := ⊥
    exact isOpen_induced_iff.mpr ⟨{0}, trivial, rfl⟩
  · have h0 : ({0} : Set (AffineSpace.loopFunctions k A)) ∈ nhds 0 := h.mem_nhds rfl
    rw [hnhds, Filter.mem_iInf_of_directed] at h0
    · obtain ⟨P, t, ht, hts⟩ := h0
      let y : AffineSpace.loopFunctions k A :=
        ⟨loopCoordinate k A a (P - 1), loopCoordinate_mem k A a _⟩
      have hy : y ∈ π P ⁻¹' t := by
        have : (0 : AffineSpace.loopFunctions k A).1 P ∈ t := ht
        simpa [π, y, loopCoordinate] using this
      have h1 := congrArg (fun x : AffineSpace.loopFunctions k A => x.1 (P - 1)) (hts hy)
      simp [y, loopCoordinate] at h1
    · intro N M
      have key (P N : ℤ) (hPN : P ≤ N) :
          Filter.comap (π P) (pure 0) ≤ Filter.comap (π N) (pure 0) := by
        intro s hs
        obtain ⟨t, ht, hts⟩ := Filter.mem_comap.mp hs
        refine Filter.mem_comap.mpr ⟨{0}, Filter.mem_pure.mpr rfl, fun x hx => hts ?_⟩
        have hx : x.1 P = 0 := hx
        show x.1 N ∈ t
        rw [← x.2 P N hPN, hx, map_zero]
        exact Filter.mem_pure.mp ht
      exact ⟨min N M, key _ _ (min_le_left _ _), key _ _ (min_le_right _ _)⟩

/-- For `U` a point (no coordinates), `Fun LU` consists of the constants. -/
theorem loopFunctions_pempty (x : AffineSpace.loopFunctions k PEmpty.{u + 1}) :
    ∃ c : k, x = algebraMap k _ c := by
  have key (N M : ℤ) (h : N ≤ M) :
      x.1 M = MvPolynomial.C (MvPolynomial.coeff 0 (x.1 N)) := by
    have e := MvPolynomial.eq_C_of_isEmpty (x.1 N)
    rw [← x.2 N M h]
    nth_rewrite 1 [e]
    simp [AffineSpace.loopTruncation]
  refine ⟨MvPolynomial.coeff 0 (x.1 0), Subtype.ext (funext fun N => ?_)⟩
  rw [key (min N 0) N (min_le_left _ _), key (min N 0) 0 (min_le_right _ _)]
  simp [MvPolynomial.algebraMap_eq]

end LoopFunctions

end AlgebraicGeometry
