import Canon.AlgebraicGeometry.HodgeStructure.Basic
import Canon.AlgebraicGeometry.HodgeStructure.DeligneTorus
import Mathlib.LinearAlgebra.DirectSum.TensorProduct

noncomputable section

universe u

open TensorProduct DirectSum

namespace HodgeStructure

variable {R : Type*} [CommRing R] [Algebra R ℝ] [Algebra R ℂ] [IsScalarTower R ℝ ℂ]
  {V W : Type*} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- The Weil operator `C = h(i)` of a Hodge structure `(V, h)`, an automorphism of `V(ℂ)` acting on
`V^{p,q}` by `i^{q-p}`; `C² = h(-1)` is `(-1)^n` on the weight-`n` part.
See more: Clay Math. Proc. 4 (Milne), §2, The Weil operator, unnumbered, p. 283.
See more: Milne, *Introduction to Shimura Varieties*, §2, The Weil operator, unnumbered, p. 27.
See more: de Cataldo–Migliorini, *The decomposition theorem*, §5.2, unnumbered (before Theorem 5.2.1),
p. 81.
Catalogue: nt-def-weil-operator. -/
def weilOperator (h : HodgeStructure R V) : Module.End ℂ (ℂ ⊗[R] V) :=
  h.hodgeAction (Units.mk0 Complex.I Complex.I_ne_zero)

/-- The tensor product of Hodge structures `(V, h)` and `(W, h')`: the Hodge structure on `V ⊗ W`
with `(V ⊗ W)^{p,q} = ⊕_{a + b = (p,q)} V^a ⊗ W^b` inside `(V ⊗ W)(ℂ) = V(ℂ) ⊗_ℂ W(ℂ)`; as
representations of `𝕊`, `h ⊗ h'`. For weights `m` and `n` it has weight `m + n`.
See more: Clay Math. Proc. 4 (Milne), §2, Tensor products of Hodge structures, unnumbered, p. 283.
See more: Milne, *Introduction to Shimura Varieties*, §2, Tensor products of Hodge structures,
unnumbered, p. 27.
Catalogue: nt-def-tensor-product-of-hodge-structures. -/
def tprod (h : HodgeStructure R V) (h' : HodgeStructure R W) : HodgeStructure R (V ⊗[R] W) where
  component pq := ⨆ (ab : (ℤ × ℤ) × (ℤ × ℤ)) (_ : ab.1 + ab.2 = pq),
    (Submodule.map₂ (TensorProduct.mk ℂ _ _) (h.component ab.1) (h'.component ab.2)).map
      (AlgebraTensorModule.distribBaseChange R ℂ V W).symm.toLinearMap
  isInternal := by
    let e := (AlgebraTensorModule.distribBaseChange R ℂ V W).symm
    obtain ⟨Φ, hΦ⟩ : ∃ Φ : (⨁ i : (ℤ × ℤ) × (ℤ × ℤ), h.component i.1 ⊗[ℂ] h'.component i.2) ≃ₗ[ℂ]
        ℂ ⊗[R] (V ⊗[R] W), ∀ (a b : ℤ × ℤ) (u : h.component a) (v : h'.component b),
          Φ (lof ℂ _ (fun i : (ℤ × ℤ) × (ℤ × ℤ) => h.component i.1 ⊗[ℂ] h'.component i.2) (a, b)
            (u ⊗ₜ v)) = e ((u : ℂ ⊗[R] V) ⊗ₜ (v : ℂ ⊗[R] W)) := by
      refine ⟨(TensorProduct.directSum ℂ ℂ (fun a => h.component a)
        (fun b => h'.component b)).symm ≪≫ₗ TensorProduct.congr
          (LinearEquiv.ofBijective (DirectSum.coeLinearMap h.component) h.isInternal)
          (LinearEquiv.ofBijective (DirectSum.coeLinearMap h'.component) h'.isInternal) ≪≫ₗ e,
        fun a b u v => ?_⟩
      rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply,
        TensorProduct.directSum_symm_lof_tmul, TensorProduct.congr_tmul]
      exact congrArg e (congrArg₂ (· ⊗ₜ[ℂ] ·) (coeLinearMap_of (A := h.component) a u)
        (coeLinearMap_of (A := h'.component) b v))
    have hind : iSupIndep fun i => LinearMap.range (lof ℂ _
        (fun i : (ℤ × ℤ) × (ℤ × ℤ) => h.component i.1 ⊗[ℂ] h'.component i.2) i) :=
      fun i => Submodule.disjoint_def.2 fun x ⟨y, hy⟩ hx => by
        have hle : ⨆ (j) (_ : j ≠ i), LinearMap.range (lof ℂ _ (fun i : (ℤ × ℤ) × (ℤ × ℤ) =>
            h.component i.1 ⊗[ℂ] h'.component i.2) j) ≤
              LinearMap.ker (DirectSum.component ℂ _ _ i) :=
          iSup₂_le fun j hj => LinearMap.range_le_ker_iff.2 (LinearMap.ext fun z => by
            simp only [LinearMap.coe_comp, Function.comp_apply, DirectSum.component.of, hj,
              ↓reduceDIte, LinearMap.zero_apply])
        have hk := hle hx
        rw [LinearMap.mem_ker, ← hy, DirectSum.component.lof_self] at hk
        rw [← hy, hk, map_zero]
    have hG : ∀ ab : (ℤ × ℤ) × (ℤ × ℤ),
        (Submodule.map₂ (TensorProduct.mk ℂ _ _) (h.component ab.1) (h'.component ab.2)).map
          e.toLinearMap ≤ (LinearMap.range (lof ℂ _ _ ab)).map Φ.toLinearMap := by
      rintro ⟨a, b⟩
      refine Submodule.map_le_iff_le_comap.2 (Submodule.map₂_le.2 fun u hu v hv => ?_)
      exact Submodule.mem_map.2 ⟨_, LinearMap.mem_range_self _ _, hΦ a b ⟨u, hu⟩ ⟨v, hv⟩⟩
    have hindG : iSupIndep fun ab : (ℤ × ℤ) × (ℤ × ℤ) => (Submodule.map₂ (TensorProduct.mk ℂ _ _)
        (h.component ab.1) (h'.component ab.2)).map e.toLinearMap :=
      (hind.map_orderIso (Submodule.orderIsoMapComap Φ)).mono fun ab =>
        (hG ab).trans_eq (Submodule.orderIsoMapComap_apply Φ _).symm
    rw [isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨fun pq => ?_, Submodule.eq_top_iff'.2 fun x => ?_⟩
    · refine (hindG.disjoint_biSup_biSup (s := {ab : (ℤ × ℤ) × (ℤ × ℤ) | ab.1 + ab.2 = pq})
        (t := {ab : (ℤ × ℤ) × (ℤ × ℤ) | ab.1 + ab.2 ≠ pq})
        (Set.disjoint_left.2 fun ab (h1 : ab.1 + ab.2 = pq) (h2 : ab.1 + ab.2 ≠ pq) => h2 h1)).mono
        (iSup₂_le fun ab hab => le_iSup₂_of_le
          (f := fun ab (_ : ab ∈ {ab : (ℤ × ℤ) × (ℤ × ℤ) | ab.1 + ab.2 = pq}) => _) ab hab le_rfl)
        (iSup₂_le fun m hm => iSup₂_le fun ab hab => le_iSup₂_of_le
          (f := fun ab (_ : ab ∈ {ab : (ℤ × ℤ) × (ℤ × ℤ) | ab.1 + ab.2 ≠ pq}) => _) ab
          (show ab.1 + ab.2 ≠ pq by rw [hab]; exact hm) le_rfl)
    · obtain ⟨y, rfl⟩ := Φ.surjective x
      induction y using DirectSum.induction_on with
      | zero => rw [map_zero]; exact zero_mem _
      | of i y =>
        obtain ⟨a, b⟩ := i
        refine Submodule.mem_iSup_of_mem (a + b) (Submodule.mem_iSup_of_mem (a, b)
          (Submodule.mem_iSup_of_mem rfl ?_))
        induction y using TensorProduct.induction_on with
        | zero => rw [map_zero, map_zero]; exact zero_mem _
        | tmul u v =>
          have := hΦ a b u v
          rw [lof_eq_of] at this
          rw [this]
          exact Submodule.mem_map_of_mem (Submodule.apply_mem_map₂ _ u.2 v.2)
        | add y z hy hz => rw [map_add, map_add]; exact add_mem hy hz
      | add y z hy hz => rw [map_add]; exact add_mem hy hz
  conj_mem p q x hx := by
    have key : ∀ (u : ℂ ⊗[R] V) (v : ℂ ⊗[R] W), TensorProduct.complexConj R (V ⊗[R] W)
        ((AlgebraTensorModule.distribBaseChange R ℂ V W).symm (u ⊗ₜ v)) =
          (AlgebraTensorModule.distribBaseChange R ℂ V W).symm
            (TensorProduct.complexConj R V u ⊗ₜ TensorProduct.complexConj R W v) := by
      intro u v
      induction u using TensorProduct.induction_on with
      | zero => simp only [TensorProduct.zero_tmul, map_zero]
      | add u u' hu hu' => simp only [TensorProduct.add_tmul, map_add, hu, hu']
      | tmul z x =>
        induction v using TensorProduct.induction_on with
        | zero => simp only [TensorProduct.tmul_zero, map_zero]
        | add v v' hv hv' => simp only [TensorProduct.tmul_add, map_add, hv, hv']
        | tmul z' y =>
          simp only [TensorProduct.complexConj, AlgebraTensorModule.distribBaseChange_symm_tmul,
            TensorProduct.map_tmul, AlgEquiv.toLinearMap_apply, AlgEquiv.restrictScalars_apply,
            Complex.conjAe_coe, map_mul, LinearMap.id_coe, id_eq]
    refine Submodule.iSup_induction _ (motive := fun x => TensorProduct.complexConj R _ x ∈ _) hx
      (fun ab x hx => ?_) (by simp only [map_zero, zero_mem]) fun x y hx hy => by
        rw [map_add]; exact add_mem hx hy
    refine Submodule.iSup_induction _ (motive := fun x => TensorProduct.complexConj R _ x ∈ _) hx
      (fun hab x hx => ?_) (by simp only [map_zero, zero_mem]) fun x y hx hy => by
        rw [map_add]; exact add_mem hx hy
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hx
    rw [TensorProduct.map₂_eq_range_lift_comp_mapIncl] at hy
    obtain ⟨t, rfl⟩ := LinearMap.mem_range.1 hy
    clear hx hy
    have hj : ((ab.1.2, ab.1.1), (ab.2.2, ab.2.1)).1 + ((ab.1.2, ab.1.1), (ab.2.2, ab.2.1)).2 =
        (q, p) := by
      simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add] at hab ⊢
      exact ⟨hab.2, hab.1⟩
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero, zero_mem]
    | tmul u v =>
      simp only [LinearMap.comp_apply, TensorProduct.mapIncl, TensorProduct.map_tmul,
        TensorProduct.lift.tmul, Submodule.subtype_apply, TensorProduct.mk_apply,
        LinearEquiv.coe_coe, key]
      exact Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem hj (Submodule.mem_map_of_mem
        (f := (AlgebraTensorModule.distribBaseChange R ℂ V W).symm.toLinearMap)
        (Submodule.apply_mem_map₂ (TensorProduct.mk ℂ _ _) (h.conj_mem _ _ _ u.2)
          (h'.conj_mem _ _ _ v.2))))
    | add t t' ht ht' => rw [map_add, map_add, map_add]; exact add_mem ht ht'

end HodgeStructure

/-- An integral Hodge structure: a free `ℤ`-module `V` of finite rank with a Hodge decomposition of
`V(ℂ) = V_ℝ(ℂ)` whose weight decomposition is defined over `ℚ`: `ℚ ⊗ V = ⊕ₙ ℚ ⊗ Vₙ`, i.e. every
`v ∈ V` has a nonzero multiple in `Σₙ Vₙ`. Rational Hodge structures are `RationalHodgeStructure`.
See more: Clay Math. Proc. 4 (Milne), §2, Hodge structures, unnumbered, p. 281.
See more: Milne, *Introduction to Shimura Varieties*, §2, Hodge structures, unnumbered, p. 24.
Catalogue: nt-def-integral-hodge-structure-rational-hodge-structure. -/
structure IntegralHodgeStructure where
  /-- The underlying lattice. -/
  carrier : Type u
  [addCommGroup : AddCommGroup carrier]
  [free : Module.Free ℤ carrier]
  [finite : Module.Finite ℤ carrier]
  /-- The Hodge decomposition of `V(ℂ)`. -/
  hodge : HodgeStructure ℤ carrier
  /-- The weight decomposition is defined over `ℚ`. -/
  exists_smul_mem_iSup_weightComponent :
    ∀ v : carrier, ∃ m : ℤ, m ≠ 0 ∧ m • v ∈ ⨆ n, hodge.weightComponent n

namespace IntegralHodgeStructure

attribute [instance] addCommGroup free finite

/-- An integral Hodge structure is used as its underlying lattice.
See more: Clay Math. Proc. 4 (Milne), §2, Hodge structures, unnumbered, p. 281.
See more: Milne, *Introduction to Shimura Varieties*, §2, Hodge structures, unnumbered, p. 24.
Catalogue: nt-def-integral-hodge-structure-rational-hodge-structure. -/
instance : CoeSort IntegralHodgeStructure.{u} (Type u) := ⟨carrier⟩

end IntegralHodgeStructure
