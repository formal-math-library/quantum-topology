import Canon.Lemmas.ClassicalLanglands.Coherent.Cohomology.Groups

/-!
# Vanishing of cohomology of quasi-coherent modules over affine opens

A quasi-coherent module has no cohomology in positive degree over an affine open: for a class
`α` on `U`, the functions `a` with `α` zero on `D(a)` form an ideal, by the Mayer–Vietoris
sequence and induction on the degree, and this ideal generates the unit ideal as `α` vanishes
locally.
-/

universe u

open CategoryTheory TopologicalSpace Opposite Limits

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {M : X.Modules}

/-- For coprime functions `a`, `b` on `U`, a section over `D(a) ⊓ D(b)` of a localizing module is
a difference of sections over `D(a)` and over `D(b)`. -/
theorem IsLocalizingOn.exists_res_sub_res_eq {U : X.Opens} (hM : M.IsLocalizingOn U)
    {a b : Γ(X, U)} (hab : IsCoprime a b) (s : Γ(M, X.basicOpen a ⊓ X.basicOpen b)) :
    ∃ (x : Γ(M, X.basicOpen a)) (y : Γ(M, X.basicOpen b)),
      M.res inf_le_left x - M.res inf_le_right y = s := by
  have hD : X.basicOpen (a * b) = X.basicOpen a ⊓ X.basicOpen b := X.basicOpen_mul a b
  obtain ⟨n, t, ht⟩ := hM.exists_lift (a * b) (M.res hD.le s)
  obtain ⟨p, q, hpq⟩ := (hab.pow (m := n) (n := n))
  let ρ {V : X.Opens} (h : V ≤ U) (r : Γ(X, U)) : Γ(X, V) := X.presheaf.map (homOfLE h).op r
  have hua : IsUnit (ρ (X.basicOpen_le a) a) :=
    RingedSpace.isUnit_res_basicOpen X.toLocallyRingedSpace.toRingedSpace a
  have hub : IsUnit (ρ (X.basicOpen_le b) b) :=
    RingedSpace.isUnit_res_basicOpen X.toLocallyRingedSpace.toRingedSpace b
  obtain ⟨ia, hia⟩ := hua.exists_left_inv
  obtain ⟨ib, hib⟩ := hub.exists_left_inv
  refine ⟨ia ^ n • M.res (X.basicOpen_le a) (q • t),
    -(ib ^ n • M.res (X.basicOpen_le b) (p • t)), res_injective_of_le hD.le hD.ge ?_⟩
  have hle : X.basicOpen (a * b) ≤ U := X.basicOpen_le _
  have ha : X.basicOpen (a * b) ≤ X.basicOpen a := hD.le.trans inf_le_left
  have hb : X.basicOpen (a * b) ≤ X.basicOpen b := hD.le.trans inf_le_right
  let σ {V : X.Opens} (h : X.basicOpen (a * b) ≤ V) (r : Γ(X, V)) :
      Γ(X, X.basicOpen (a * b)) := X.presheaf.map (homOfLE h).op r
  have hinv {V : X.Opens} (hV : V ≤ U) (h : X.basicOpen (a * b) ≤ V) (i : Γ(X, V)) (r : Γ(X, U))
      (hi : i * ρ hV r = 1) : σ h i * ρ hle r = 1 := by
    have h' := congr(X.presheaf.map (homOfLE h).op $hi)
    simp only [map_mul, map_one, ρ, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
      homOfLE_comp] at h'
    exact h'
  have key (i : Γ(X, X.basicOpen (a * b))) (c : Γ(X, U)) :
      i ^ n • M.res hle (c • t) = (i ^ n * ρ hle c * ρ hle (a * b) ^ n) • M.res hD.le s := by
    rw [res_smul, ht, ← mul_smul, ← mul_smul]
  have hm : ρ hle (a * b) = ρ hle a * ρ hle b := map_mul _ _ _
  have h1 : M.res ha (ia ^ n • M.res (X.basicOpen_le a) (q • t)) =
      (ρ hle q * ρ hle b ^ n) • M.res hD.le s := by
    rw [res_smul, res_res, map_pow]
    refine (key (σ ha ia) q).trans ?_
    congr 1
    rw [hm, mul_pow, show σ ha ia ^ n * ρ hle q * (ρ hle a ^ n * ρ hle b ^ n) =
      (σ ha ia * ρ hle a) ^ n * (ρ hle q * ρ hle b ^ n) by ring,
      hinv (X.basicOpen_le a) ha ia a hia, one_pow, one_mul]
  have h2 : M.res hb (ib ^ n • M.res (X.basicOpen_le b) (p • t)) =
      (ρ hle p * ρ hle a ^ n) • M.res hD.le s := by
    rw [res_smul, res_res, map_pow]
    refine (key (σ hb ib) p).trans ?_
    congr 1
    rw [hm, mul_pow, show σ hb ib ^ n * ρ hle p * (ρ hle a ^ n * ρ hle b ^ n) =
      (σ hb ib * ρ hle b) ^ n * (ρ hle p * ρ hle a ^ n) by ring,
      hinv (X.basicOpen_le b) hb ib b hib, one_pow, one_mul]
  have h3 : ρ hle q * ρ hle b ^ n + ρ hle p * ρ hle a ^ n = 1 := by
    simp only [ρ, ← map_pow, ← map_mul, ← map_add]
    rw [add_comm, hpq, map_one]
  rw [show ∀ x y : Γ(M, X.basicOpen a ⊓ X.basicOpen b), M.res hD.le (x - y) =
    M.res hD.le x - M.res hD.le y from fun x y ↦ map_sub _ x y, res_res, res_res,
    show ∀ y : Γ(M, X.basicOpen b), M.res hb (-y) = -M.res hb y from fun y ↦ map_neg _ y]
  rw [h1, h2, sub_neg_eq_add, ← add_smul, h3, one_smul]

/-- Quasi-coherent modules are acyclic on affine opens. -/
theorem isAcyclicOn_of_isAffineOpen [M.IsQuasicoherent] {U : X.Opens} (hU : IsAffineOpen U) :
    M.IsAcyclicOn U := by
  intro n
  induction n using Nat.strong_induction_on generalizing U with
  | _ n ih =>
    intro α
    let I : Ideal Γ(X, U) :=
      { carrier := {a | openCohomologyRes (X.basicOpen_le a) α = 0}
        zero_mem' := by
          have h : X.basicOpen (0 : Γ(X, U)) ≤ ⊥ := (X.basicOpen_zero U).le
          change openCohomologyRes _ α = 0
          rw [← openCohomologyRes_res h bot_le α, openCohomology_bot_eq_zero (openCohomologyRes _ α),
            openCohomologyRes, Abelian.Ext.comp_zero]
        smul_mem' := fun c a (ha : openCohomologyRes _ α = 0) ↦ by
          change openCohomologyRes _ α = 0
          have h : X.basicOpen (c * a) ≤ X.basicOpen a := by
            rw [X.basicOpen_mul]; exact inf_le_right
          rw [smul_eq_mul, ← openCohomologyRes_res h (X.basicOpen_le a) α, ha, openCohomologyRes,
            Abelian.Ext.comp_zero]
        add_mem' := fun {a b} (ha : openCohomologyRes _ α = 0) (hb : openCohomologyRes _ α = 0) ↦ by
          change openCohomologyRes _ α = 0
          let W := X.basicOpen (a + b)
          have hW : IsAffineOpen W := hU.basicOpen _
          let ρ : Γ(X, U) → Γ(X, W) := fun r ↦ X.presheaf.map (homOfLE (X.basicOpen_le (a + b))).op r
          have hunit : IsUnit (ρ (a + b)) :=
            RingedSpace.isUnit_res_basicOpen X.toLocallyRingedSpace.toRingedSpace (a + b)
          have hsum : ρ (a + b) = ρ a + ρ b := map_add _ _ _
          obtain ⟨i, hi⟩ := hunit.exists_left_inv
          have hco : IsCoprime (ρ a) (ρ b) := ⟨i, i, by rw [← hi, hsum, mul_add]⟩
          have hcov : X.basicOpen (ρ a) ⊔ X.basicOpen (ρ b) = W := by
            refine le_antisymm (sup_le (X.basicOpen_le _) (X.basicOpen_le _)) ?_
            refine le_of_eq_of_le ?_ (X.basicOpen_add_le (ρ a) (ρ b))
            rw [← hsum]
            exact (X.basicOpen_of_isUnit hunit).symm
          have hDa : X.basicOpen (ρ a) ≤ X.basicOpen a :=
            (X.basicOpen_res _ _).trans_le inf_le_right
          have hDb : X.basicOpen (ρ b) ≤ X.basicOpen b :=
            (X.basicOpen_res _ _).trans_le inf_le_right
          let α' : openCohomology (X.basicOpen (ρ a) ⊔ X.basicOpen (ρ b)) M (n + 1) :=
            openCohomologyRes (hcov.trans_le (X.basicOpen_le _)) α
          suffices hα' : α' = 0 by
            rw [← openCohomologyRes_res hcov.ge (hcov.trans_le (X.basicOpen_le _)) α]
            exact (congrArg _ hα').trans (Abelian.Ext.comp_zero _ _ _ _ _)
          have hva : openCohomologyRes le_sup_left α' = 0 := by
            rw [openCohomologyRes_res, ← openCohomologyRes_res hDa (X.basicOpen_le a) α, ha,
              openCohomologyRes, Abelian.Ext.comp_zero]
          have hvb : openCohomologyRes le_sup_right α' = 0 := by
            rw [openCohomologyRes_res, ← openCohomologyRes_res hDb (X.basicOpen_le b) α, hb,
              openCohomologyRes, Abelian.Ext.comp_zero]
          refine eq_zero_of_res_eq_zero α' hva hvb fun β ↦ ?_
          rcases n with _ | m
          · obtain ⟨s, rfl⟩ := exists_openCohomologyMk₀ β
            obtain ⟨x, y, hxy⟩ :=
              (isLocalizingOn_of_isAffineOpen hW).exists_res_sub_res_eq hco s
            refine ⟨openCohomologyMk₀ x, openCohomologyMk₀ y, ?_⟩
            rw [openCohomologyRes_mk₀, openCohomologyRes_mk₀, ← hxy]
            simp [openCohomologyMk₀, sub_eq_add_neg, Abelian.Ext.mk₀_add, Abelian.Ext.mk₀_neg]
          · have hab : IsAffineOpen (X.basicOpen (ρ a) ⊓ X.basicOpen (ρ b)) := by
              rw [← X.basicOpen_mul]; exact hW.basicOpen _
            exact ⟨0, 0, by simp [openCohomologyRes, ih m (by omega) hab β]⟩ }
    have hI : I = ⊤ := by
      rw [← Ideal.span_eq I, ← hU.self_le_iSup_basicOpen_iff]
      intro x hx
      obtain ⟨V, hV, hxV, hα⟩ := exists_openCohomologyRes_eq_zero α x hx
      obtain ⟨a, haV, hxa⟩ := hU.exists_basicOpen_le ⟨x, hxV⟩ hx
      have ha : a ∈ I := by
        change openCohomologyRes _ α = 0
        rw [← openCohomologyRes_res haV hV α, hα, openCohomologyRes, Abelian.Ext.comp_zero]
      exact Opens.mem_iSup.mpr ⟨⟨a, ha⟩, hxa⟩
    have h1 : openCohomologyRes (X.basicOpen_le (1 : Γ(X, U))) α = 0 :=
      show (1 : Γ(X, U)) ∈ I from hI ▸ Submodule.mem_top
    have h := congr(openCohomologyRes (X.basicOpen_one (U := U)).ge $h1)
    rw [openCohomologyRes_res] at h
    refine Eq.trans ?_ (h.trans (Abelian.Ext.comp_zero _ _ _ _ _))
    have hid : freeOpenMap (le_refl U) = 𝟙 (freeOpen U) :=
      freeOpen_hom_ext (by
        rw [← Category.comp_id (freeOpenMap _), freeOpenEquiv_map_comp, res_self])
    simp [openCohomologyRes, hid]

end AlgebraicGeometry.Scheme.Modules
