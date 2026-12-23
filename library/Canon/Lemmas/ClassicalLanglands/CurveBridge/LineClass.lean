import Canon.Lemmas.ClassicalLanglands.CurveBridge.Degree
import Canon.Lemmas.ClassicalLanglands.CurveBridge.DivisorSheaf
import Canon.Lemmas.ClassicalLanglands.CurveBridge.FrameIso
import Canon.Lemmas.ClassicalLanglands.CurveBridge.OperationFrames
import Canon.Lemmas.ClassicalLanglands.CurveField.DivisorClass
import Canon.Lemmas.ClassicalLanglands.FrameRank

/-!
# Line bundles and divisors

On a smooth projective connected curve a rational section of a line bundle has a divisor; line
bundles with rational sections of one divisor are isomorphic, the sheaf of a divisor has a
rational section of that divisor and divisors add under tensor products.

## Main definitions

* `CurveBridge.HasLineFrames`, `CurveBridge.IsDivisorOf`.

## Main results

* `CurveBridge.exists_isDivisorOf`, `CurveBridge.IsDivisorOf.eq`, `CurveBridge.IsDivisorOf.smul`.
* `CurveBridge.nonempty_iso_of_isDivisorOf`, `CurveBridge.exists_isDivisorOf_divisorFamily`,
  `CurveBridge.exists_isDivisorOf_tensorObj`.
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite AlgebraicSet Module

noncomputable section

namespace ClassicalLanglands.CurveBridge

variable {X : Scheme.{u}}

/-- A module with a frame of one section around every point. -/
def HasLineFrames (M : X.Modules) : Prop :=
  ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (t : Γ(M, U)), IsFrame M fun _ : Fin 1 ↦ t

/-- A locally free sheaf of rank one has frames of one section. -/
theorem hasLineFrames_of_isLocallyFreeOfRank {M : X.Modules}
    (h : Scheme.Modules.IsLocallyFreeOfRank 1 M) : HasLineFrames M := fun x ↦ by
  obtain ⟨U, hx, e, he⟩ := exists_frame_fin h x
  exact ⟨U, hx, e 0, (funext fun i ↦ by rw [Subsingleton.elim i 0] : e = fun _ ↦ e 0) ▸ he⟩

namespace HasLineFrames

variable {M N : X.Modules}

/-- Frames of one section are frames. -/
theorem hasFrames (h : HasLineFrames M) : HasFrames M := fun x ↦
  have ⟨U, hx, _, ht⟩ := h x
  ⟨U, hx, 1, _, ht⟩

/-- A module with frames of one section is locally free of rank one. -/
theorem isLocallyFreeOfRank (h : HasLineFrames M) : Scheme.Modules.IsLocallyFreeOfRank 1 M :=
  Scheme.Modules.isLocallyFreeOfRank_of_frames fun x ↦
    have ⟨U, hx, _, ht⟩ := h x
    ⟨U, _, hx, ht⟩

/-- A tensor product of modules with frames of one section has such frames. -/
theorem tensorObj (hM : HasLineFrames M) (hN : HasLineFrames N) :
    HasLineFrames (Scheme.Modules.tensorObj M N) := fun x ↦ by
  obtain ⟨U, hx, t, ht⟩ := hM x
  obtain ⟨V, hy, s, hs⟩ := hN x
  have h := (ht.restrict (inf_le_left : U ⊓ V ≤ U)).tmul (hs.restrict inf_le_right)
  exact ⟨U ⊓ V, ⟨hx, hy⟩, _, h.reindex (finProdFinEquiv.symm : Fin (1 * 1) ≃ Fin 1 × Fin 1)⟩

variable [AlgebraicGeometry.IsIntegral X]

/-- The generic fibre is a line. -/
theorem finrank_eq_one (h : HasLineFrames M) :
    finrank X.functionField (GenericFibre M) = 1 := by
  obtain ⟨U, hx, t, ht⟩ := h (genericPoint X)
  have : Nonempty U := ⟨⟨_, hx⟩⟩
  exact (finrank_eq_card ht).trans (Fintype.card_fin 1)

end HasLineFrames

variable [AlgebraicGeometry.IsIntegral X]

/-- A module with frames whose generic fibre is a line has frames of one section. -/
theorem hasLineFrames_of_finrank_eq_one {M : X.Modules} (hM : HasFrames M)
    (h1 : finrank X.functionField (GenericFibre M) = 1) : HasLineFrames M := fun x ↦ by
  obtain ⟨U, hx, n, e, he⟩ := hM x
  have : Nonempty U := ⟨⟨_, hx⟩⟩
  obtain rfl : n = 1 := (Fintype.card_fin n).symm.trans ((finrank_eq_card he).symm.trans h1)
  exact ⟨U, hx, e 0, (funext fun i ↦ by rw [Subsingleton.elim i 0] : e = fun _ ↦ e 0) ▸ he⟩

variable {k : Type u} [Field k] [IsAlgClosed k] (f : X ⟶ Spec (.of k)) [IsSmoothProjectiveCurve f]

/-- A vector of the generic fibre of a line bundle has divisor `D`: its multiples in the stalk at
a place are those by functions with poles bounded by `D`. -/
def IsDivisorOf (M : X.Modules) : GenericFibre M →
    (letI := functionFieldAlgebra f; Place k X.functionField →₀ ℤ) → Prop :=
  letI := functionFieldAlgebra f
  letI := fibreModule f M
  fun v D ↦ ∀ (P : Place k X.functionField) (g : X.functionField),
    g • v ∈ lattice f M P ↔ g ∈ CurveField.divisorLattice D P

variable {f} {M N : X.Modules}
  {D E : letI := functionFieldAlgebra f; Place k X.functionField →₀ ℤ} {v : GenericFibre M}

/-- The multiples of a frame in the stalk at a closed point. -/
theorem smul_frame_mem_lattice_iff {U : X.Opens} [Nonempty U] {t : Γ(M, U)}
    (ht : IsFrame M fun _ : Fin 1 ↦ t) (y : closedPoints X) (hy : y.1 ∈ U) (a : X.functionField) :
    letI := functionFieldAlgebra f
    letI := fibreModule f M
    a • toFibre M U t ∈ lattice f M (toPlace f y) ↔ a ∈ (toPlace f y).ring := by
  let _ := functionFieldAlgebra f
  let _ := fibreModule f M
  rw [mem_lattice_toPlace, ht.mem_stalkSubgroup_iff hy, mem_toPlace_ring_iff]
  have hrepr : ∀ i, ht.fibreBasis.repr (a • toFibre M U t) i = a := fun i ↦ by
    rw [map_smul, ← ht.fibreBasis_apply i, Basis.repr_self, Finsupp.smul_single,
      Finsupp.single_eq_same, smul_eq_mul, mul_one]
  exact ⟨fun h ↦ hrepr 0 ▸ h 0, fun h i ↦ (hrepr i).symm ▸ h⟩

/-- The divisor is the order of the coordinate in a frame. -/
theorem IsDivisorOf.ord_eq (h : IsDivisorOf f M v D) {U : X.Opens} [Nonempty U] {t : Γ(M, U)}
    (ht : IsFrame M fun _ : Fin 1 ↦ t) (y : closedPoints X) (hy : y.1 ∈ U) {a : X.functionField}
    (ha : a ≠ 0) (hv : v = a • toFibre M U t) :
    letI := functionFieldAlgebra f
    CurveField.ord (toPlace f y) a = D (toPlace f y) := by
  let _ := functionFieldAlgebra f
  let _ := fibreModule f M
  obtain ⟨π, hπ0, hπ⟩ := CurveField.exists_ord_eq_one (toPlace f y)
  have key : ∀ n : ℤ, -D (toPlace f y) ≤ n ↔ 0 ≤ n + CurveField.ord (toPlace f y) a := fun n ↦ by
    have := h (toPlace f y) (π ^ n)
    rw [hv, smul_smul, smul_frame_mem_lattice_iff ht y hy, CurveField.divisorLattice,
      CurveField.mem_ordGE, or_iff_right (zpow_ne_zero _ hπ0),
      CurveField.mem_ring_iff _ (mul_ne_zero (zpow_ne_zero _ hπ0) ha),
      CurveField.ord_mul _ (zpow_ne_zero _ hπ0) ha, CurveField.ord_zpow, hπ, mul_one] at this
    exact this.symm
  have h1 := (key (-D (toPlace f y))).1 le_rfl
  have h2 := (key (-CurveField.ord (toPlace f y) a)).2 (by omega)
  omega

/-- A vector with the orders of a divisor as coordinates in frames has that divisor. -/
theorem isDivisorOf_of_ord
    (h : letI := functionFieldAlgebra f
      ∀ y : closedPoints X, ∃ (U : X.Opens) (hy : y.1 ∈ U) (t : Γ(M, U)) (a : X.functionField),
        haveI : Nonempty U := ⟨⟨_, hy⟩⟩
        IsFrame M (fun _ : Fin 1 ↦ t) ∧ a ≠ 0 ∧ v = a • toFibre M U t ∧
          CurveField.ord (toPlace f y) a = D (toPlace f y)) :
    IsDivisorOf f M v D := by
  let _ := functionFieldAlgebra f
  let _ := fibreModule f M
  intro P g
  obtain ⟨y, rfl⟩ := (placeEquiv f).surjective P
  obtain ⟨U, hy, t, a, ht, ha, hv, hord⟩ := h y
  have : Nonempty U := ⟨⟨_, hy⟩⟩
  change g • v ∈ lattice f M (toPlace f y) ↔ g ∈ CurveField.divisorLattice D (toPlace f y)
  rw [hv, smul_smul, smul_frame_mem_lattice_iff ht y hy, CurveField.divisorLattice,
    CurveField.mem_ordGE]
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  rw [or_iff_right hg, CurveField.mem_ring_iff _ (mul_ne_zero hg ha),
    CurveField.ord_mul _ hg ha, hord]
  omega

/-- The coordinate of a non-zero vector in a frame. -/
theorem exists_eq_smul_toFibre {U : X.Opens} [Nonempty U] {t : Γ(M, U)}
    (ht : IsFrame M fun _ : Fin 1 ↦ t) (hv : v ≠ 0) :
    ∃ a : X.functionField, a ≠ 0 ∧ v = a • toFibre M U t := by
  refine ⟨ht.fibreBasis.repr v 0, fun h0 ↦ hv (ht.fibreBasis.repr.injective (Finsupp.ext fun i ↦ ?_)),
    ?_⟩
  · rw [Subsingleton.elim i 0, h0]
    simp
  · conv_lhs => rw [← ht.fibreBasis.sum_repr v]
    rw [Fin.sum_univ_one, ht.fibreBasis_apply]

/-- A vector has one divisor. -/
theorem IsDivisorOf.eq (hM : HasLineFrames M) (hv : v ≠ 0) (hD : IsDivisorOf f M v D)
    (hE : IsDivisorOf f M v E) : D = E := by
  let _ := functionFieldAlgebra f
  refine Finsupp.ext fun P ↦ ?_
  obtain ⟨y, rfl⟩ := (placeEquiv f).surjective P
  obtain ⟨U, hy, t, ht⟩ := hM y.1
  have : Nonempty U := ⟨⟨_, hy⟩⟩
  obtain ⟨a, ha, hva⟩ := exists_eq_smul_toFibre ht hv
  exact (hD.ord_eq ht y hy ha hva).symm.trans (hE.ord_eq ht y hy ha hva)

/-- The divisor of a multiple. -/
theorem IsDivisorOf.smul (hM : HasLineFrames M) (hv : v ≠ 0) (hD : IsDivisorOf f M v D)
    {h : X.functionField} (hh : h ≠ 0) :
    letI := functionFieldAlgebra f
    haveI := isCurveField f
    IsDivisorOf f M (h • v) (CurveField.principal h + D) := by
  let _ := functionFieldAlgebra f
  have := isCurveField f
  refine isDivisorOf_of_ord fun y ↦ ?_
  obtain ⟨U, hy, t, ht⟩ := hM y.1
  have : Nonempty U := ⟨⟨_, hy⟩⟩
  obtain ⟨a, ha, hva⟩ := exists_eq_smul_toFibre ht hv
  refine ⟨U, hy, t, h * a, ht, mul_ne_zero hh ha, by rw [hva, smul_smul], ?_⟩
  rw [CurveField.ord_mul _ hh ha, Finsupp.add_apply, CurveField.principal_apply,
    hD.ord_eq ht y hy ha hva]

/-- An isomorphism keeps divisors. -/
theorem IsDivisorOf.map (hD : IsDivisorOf f M v D) (φ : M ≅ N) :
    IsDivisorOf f N (fibreEquiv φ v) D := by
  let _ := functionFieldAlgebra f
  let _ := fibreModule f M
  let _ := fibreModule f N
  intro P g
  obtain ⟨y, rfl⟩ := (placeEquiv f).surjective P
  refine Iff.trans ?_ (hD (placeEquiv f y) g)
  change g • fibreEquiv φ v ∈ lattice f N (toPlace f y) ↔ g • v ∈ lattice f M (toPlace f y)
  rw [mem_lattice_toPlace, mem_lattice_toPlace, ← map_smul, mem_stalkSubgroup_fibreEquiv_iff]

variable (f) in
/-- Every non-zero vector of the generic fibre of a line bundle has a divisor. -/
theorem exists_isDivisorOf (hM : HasLineFrames M) (hv : v ≠ 0) :
    ∃ D, IsDivisorOf f M v D := by
  let _ := functionFieldAlgebra f
  let _ := fibreModule f M
  have := fibreModule_isScalarTower f M
  have := isCurveField f
  exact CurveField.exists_divisor_of_isLatticeFamily hM.finrank_eq_one
    (isLatticeFamily_lattice f hM.hasFrames) hv

/-- **Line bundles with rational sections of one divisor are isomorphic.** -/
theorem nonempty_iso_of_isDivisorOf (hM : HasLineFrames M) (hN : HasLineFrames N) (hv : v ≠ 0)
    {w : GenericFibre N} (hw : w ≠ 0) (hD : IsDivisorOf f M v D) (hE : IsDivisorOf f N w D) :
    Nonempty (M ≅ N) := by
  let _ := functionFieldAlgebra f
  let _ := fibreModule f M
  let _ := fibreModule f N
  let b := FiniteDimensional.basisSingleton (Fin 1) hM.finrank_eq_one v hv
  let b' := FiniteDimensional.basisSingleton (Fin 1) hN.finrank_eq_one w hw
  let φ : GenericFibre M ≃ₗ[X.functionField] GenericFibre N := b.equiv b' (Equiv.refl _)
  have hφv : φ v = w := by
    have := b.equiv_apply 0 b' (Equiv.refl _)
    simpa [b, b', φ] using this
  refine nonempty_iso_of_stalks hM.hasFrames hN.hasFrames φ fun x u ↦ ?_
  obtain ⟨g, rfl⟩ : ∃ g : X.functionField, g • v = u :=
    exists_smul_eq_of_finrank_eq_one hM.finrank_eq_one hv u
  rw [map_smul, hφv]
  rcases eq_genericPoint_or_isClosed f x with rfl | hx
  · have hgen {L : X.Modules} (z : GenericFibre L) : z ∈ stalkSubgroup L (genericPoint X) := by
      obtain ⟨U, hU, s, rfl⟩ := exists_toFibre_eq_of_fibre z
      have : Nonempty U := ⟨⟨_, hU⟩⟩
      exact toFibre_mem_stalkSubgroup s hU
    exact iff_of_true (hgen _) (hgen _)
  · rw [← mem_lattice_toPlace f (x := ⟨x, hx⟩), ← mem_lattice_toPlace f (x := ⟨x, hx⟩), hD, hE]

variable (f) in
/-- **The sheaf of a divisor has a rational section of that divisor.** -/
theorem exists_isDivisorOf_divisorFamily
    (D : letI := functionFieldAlgebra f; Place k X.functionField →₀ ℤ) :
    HasLineFrames (divisorFamily f D).sheaf ∧
      ∃ v : GenericFibre (divisorFamily f D).sheaf,
        v ≠ 0 ∧ IsDivisorOf f (divisorFamily f D).sheaf v D := by
  let _ := functionFieldAlgebra f
  have := isCurveField f
  refine ⟨fun x ↦ ?_, ?_⟩
  · obtain ⟨U, c, hc, hx, -, -, ht⟩ := exists_isFrame_divisorSection f D x
    exact ⟨U, hx, _, ht⟩
  obtain ⟨U₀, c₀, hc₀, hη, hc₀0, -, ht₀⟩ := exists_isFrame_divisorSection f D (genericPoint X)
  have : Nonempty U₀ := ⟨⟨_, hη⟩⟩
  refine ⟨c₀⁻¹ • toFibre _ U₀ (divisorSection f D U₀ c₀ hc₀), smul_ne_zero (inv_ne_zero hc₀0)
    (ht₀.linearIndependent_toFibre.ne_zero 0), isDivisorOf_of_ord fun y ↦ ?_⟩
  obtain ⟨U, c, hc, hy, hc0, hord, ht⟩ := exists_isFrame_divisorSection f D y.1
  have : Nonempty U := ⟨⟨_, hy⟩⟩
  have : Nonempty (U₀ ⊓ U : X.Opens) := ⟨⟨_, hη, genericPoint_mem U⟩⟩
  refine ⟨U, hy, _, c⁻¹, ht, inv_ne_zero hc0, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := (ht (U₀ ⊓ U) inf_le_right).2
      ((divisorFamily f D).sheaf.presheaf.map (homOfLE inf_le_left).op
        (divisorSection f D U₀ c₀ hc₀))
    have hval := congrArg
      (fun s ↦ divisorValue f D s
        (⟨genericPoint X, hη, genericPoint_mem U⟩ : (U₀ ⊓ U : X.Opens))) ha
    simp only [divisorValue_frameMap] at hval
    rw [frameMap, Fin.sum_univ_one] at ha
    rw [germ_smul_eq] at hval
    replace hval : X.germToFunctionField (U₀ ⊓ U) (a 0) * c = c₀ := hval
    have hfib := congrArg (toFibre (divisorFamily f D).sheaf (U₀ ⊓ U)) ha
    rw [toFibre_smul, toFibre_res, toFibre_res] at hfib
    rw [← hfib, smul_smul]
    congr 1
    have ha0 : X.germToFunctionField (U₀ ⊓ U) (a 0) ≠ 0 := fun h0 ↦
      hc₀0 (by rw [← hval, h0, zero_mul])
    rw [← hval]
    field_simp
  · rw [CurveField.ord_inv, hord y hy, neg_neg]

/-- **Divisors add under tensor products.** -/
theorem exists_isDivisorOf_tensorObj (hM : HasLineFrames M) (hN : HasLineFrames N)
    {w : GenericFibre N} (hv : v ≠ 0) (hw : w ≠ 0) (hD : IsDivisorOf f M v D)
    (hE : IsDivisorOf f N w E) :
    ∃ u : GenericFibre (Scheme.Modules.tensorObj M N),
      u ≠ 0 ∧ IsDivisorOf f (Scheme.Modules.tensorObj M N) u (D + E) := by
  let _ := functionFieldAlgebra f
  obtain ⟨U, hU, t, ht⟩ := hM (genericPoint X)
  obtain ⟨V, hV, s, hs⟩ := hN (genericPoint X)
  have : Nonempty U := ⟨⟨_, hU⟩⟩
  have : Nonempty V := ⟨⟨_, hV⟩⟩
  obtain ⟨a, ha, hva⟩ := exists_eq_smul_toFibre ht hv
  obtain ⟨b, hb, hwb⟩ := exists_eq_smul_toFibre hs hw
  have : Nonempty (U ⊓ V : X.Opens) := ⟨⟨_, hU, hV⟩⟩
  have hts := (ht.restrict (inf_le_left : U ⊓ V ≤ U)).tmul (hs.restrict inf_le_right)
  refine ⟨(a * b) • toFibre _ (U ⊓ V) (Scheme.Modules.tmul
      (M.presheaf.map (homOfLE inf_le_left).op t) (N.presheaf.map (homOfLE inf_le_right).op s)),
    smul_ne_zero (mul_ne_zero ha hb) (hts.linearIndependent_toFibre.ne_zero (0, 0)),
    isDivisorOf_of_ord fun y ↦ ?_⟩
  obtain ⟨U', hy₁, t', ht'⟩ := hM y.1
  obtain ⟨V', hy₂, s', hs'⟩ := hN y.1
  let W : X.Opens := U' ⊓ V'
  have : Nonempty W := ⟨⟨_, hy₁, hy₂⟩⟩
  have : Nonempty U' := ⟨⟨_, hy₁⟩⟩
  have : Nonempty V' := ⟨⟨_, hy₂⟩⟩
  let W₀ : X.Opens := U ⊓ V ⊓ W
  have : Nonempty W₀ := ⟨⟨_, ⟨hU, hV⟩, genericPoint_mem W⟩⟩
  obtain ⟨α, hα⟩ := ((ht'.restrict (inf_le_left : W ≤ U')) W₀ inf_le_right).2
    (M.presheaf.map (homOfLE (inf_le_left.trans inf_le_left : W₀ ≤ U)).op t)
  obtain ⟨β, hβ⟩ := ((hs'.restrict (inf_le_right : W ≤ V')) W₀ inf_le_right).2
    (N.presheaf.map (homOfLE (inf_le_left.trans inf_le_right : W₀ ≤ V)).op s)
  rw [frameMap, Fin.sum_univ_one] at hα hβ
  let g₁ := X.germToFunctionField W₀ (α 0)
  let g₂ := X.germToFunctionField W₀ (β 0)
  have h1 : toFibre M U t = g₁ • toFibre M U' t' := by
    have := congrArg (toFibre M W₀) hα
    rwa [toFibre_smul, toFibre_res, toFibre_res, toFibre_res, eq_comm] at this
  have h2 : toFibre N V s = g₂ • toFibre N V' s' := by
    have := congrArg (toFibre N W₀) hβ
    rwa [toFibre_smul, toFibre_res, toFibre_res, toFibre_res, eq_comm] at this
  have ha' : a * g₁ ≠ 0 := fun h0 ↦ hv (by rw [hva, h1, smul_smul, h0, zero_smul])
  have hb' : b * g₂ ≠ 0 := fun h0 ↦ hw (by rw [hwb, h2, smul_smul, h0, zero_smul])
  refine ⟨W, ⟨hy₁, hy₂⟩, Scheme.Modules.tmul (M.presheaf.map (homOfLE inf_le_left).op t')
      (N.presheaf.map (homOfLE inf_le_right).op s'), a * g₁ * (b * g₂),
    ((ht'.restrict _).tmul (hs'.restrict _)).reindex
      (finProdFinEquiv.symm : Fin (1 * 1) ≃ Fin 1 × Fin 1),
    mul_ne_zero ha' hb', ?_, ?_⟩
  · have key : toFibre (Scheme.Modules.tensorObj M N) (U ⊓ V) (Scheme.Modules.tmul
        (M.presheaf.map (homOfLE inf_le_left).op t) (N.presheaf.map (homOfLE inf_le_right).op s)) =
        (g₁ * g₂) • toFibre (Scheme.Modules.tensorObj M N) W (Scheme.Modules.tmul
          (M.presheaf.map (homOfLE inf_le_left).op t')
          (N.presheaf.map (homOfLE inf_le_right).op s')) := by
      rw [← toFibre_res (inf_le_left : W₀ ≤ U ⊓ V),
        ← toFibre_res (inf_le_right : W₀ ≤ W) (Scheme.Modules.tmul _ _),
        show g₁ * g₂ = X.germToFunctionField W₀ (α 0 * β 0) from (map_mul _ _ _).symm,
        ← toFibre_smul]
      refine congrArg _ ((Scheme.Modules.res_tmul (inf_le_left : W₀ ≤ U ⊓ V) _ _).trans ?_)
      rw [show (Scheme.Modules.tensorObj M N).presheaf.map (homOfLE (inf_le_right : W₀ ≤ W)).op _ = _
          from Scheme.Modules.res_tmul (inf_le_right : W₀ ≤ W) _ _,
        Scheme.Modules.sectionRes_sectionRes, Scheme.Modules.sectionRes_sectionRes, mul_smul,
        ← Scheme.Modules.tmul_smul_right, ← Scheme.Modules.smul_tmul_left]
      exact congrArg₂ Scheme.Modules.tmul hα.symm hβ.symm
    rw [key, smul_smul]
    congr 1
    ring
  · rw [CurveField.ord_mul _ ha' hb', Finsupp.add_apply,
      hD.ord_eq ht' y hy₁ ha' (by rw [hva, h1, smul_smul]),
      hE.ord_eq hs' y hy₂ hb' (by rw [hwb, h2, smul_smul])]

end ClassicalLanglands.CurveBridge
