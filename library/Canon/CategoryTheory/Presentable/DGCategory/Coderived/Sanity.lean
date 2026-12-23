import Canon.CategoryTheory.Presentable.DGCategory.Coderived

open CategoryTheory Limits MonoidalCategory

universe u

namespace CurvedDGAlgebra
variable {k : Type u} [CommRing k]

/-- Every dg-algebra is a curved dg-algebra with curvature `0`.
Catalogue: rt-def-curved-differential-graded-algebra. -/
theorem nonempty_of_dgAlgebra (A : CochainComplex (ModuleCat.{u} k) ℤ) [MonObj A] :
    Nonempty (CurvedDGAlgebra A) :=
  ⟨{ curvature := 0, d_curvature := map_zero _,
     curvature_comm := fun n a => by simp only [map_zero, LinearMap.zero_apply] }⟩

/-- The ground ring `k` (in degree `0`) carries only the zero curvature, as the curvature lives
in degree `2`.
Catalogue: rt-def-curved-differential-graded-algebra. -/
theorem curvature_eq_zero_of_unit
    (C : CurvedDGAlgebra (𝟙_ (CochainComplex (ModuleCat.{u} k) ℤ))) : C.curvature = 0 :=
  @Subsingleton.elim _ (ModuleCat.subsingleton_of_isZero
    (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat.{u} k)) 2
      (by decide))) _ _

variable {A : CochainComplex (ModuleCat.{u} k) ℤ} [MonObj A] {C : CurvedDGAlgebra A}

/-- The curvature annihilates every cocycle of a curved module (`cm = d(dm) = 0` if `dm = 0`).
Catalogue: rt-def-module-curved-dg-algebra. -/
theorem curvature_act_of_d_eq_zero (M : C.CurvedModule) (n : ℤ) (m : M.X n)
    (hm : M.d n m = 0) : M.act 2 n (n + 1 + 1) (by omega) C.curvature m = 0 := by
  rw [← M.d_d, hm, map_zero]

/-- Over `(A, 0)` a curved module is a dg-module, `d² = 0`.
Catalogue: rt-def-module-curved-dg-algebra. -/
theorem d_d_of_curvature_eq_zero (hC : C.curvature = 0) (M : C.CurvedModule) (n : ℤ)
    (m : M.X n) : M.d (n + 1) (M.d n m) = 0 := by
  rw [M.d_d, hC, LinearMap.map_zero₂]

/-- The zero closed map. -/
def zeroHom (M N : C.CurvedModule) : M ⟶ N :=
  (ClosedHom.mk (fun _ => 0) (fun _ _ _ _ _ _ => by simp only [LinearMap.zero_apply, map_zero])
    (fun _ _ => by simp only [LinearMap.zero_apply, map_zero]) : ClosedHom M N)

/-- The identity closed map is the identity in each degree. -/
@[simp]
lemma id_f (M : C.CurvedModule) (n : ℤ) (x : M.X n) : (𝟙 M : M ⟶ M).f n x = x := rfl

/-- The cone of an identity is contractible: `𝟙 ∼ 0` via `h(y, x) = (0, y)`.
Catalogue: rt-def-module-curved-dg-algebra. -/
theorem homotopic_id_zero_cone_id (M : C.CurvedModule) :
    Homotopic (𝟙 (cone (𝟙 M))) (zeroHom _ _) := by
  refine ⟨fun n => LinearMap.inr k _ _ ∘ₗ LinearMap.fst k _ _, fun i j n hij a p => ?_,
    fun n p => ?_⟩
  · change ((0, M.act i (j + 1) (n + 1) (by omega) a p.1) : M.X n × M.X (n + 1)) =
      (i.negOnePow : ℤ) • (M.act i j n hij a 0,
        (i.negOnePow : ℤ) • M.act i (j + 1) (n + 1) (by omega) a p.1)
    refine Prod.ext (by simp only [map_zero, Prod.smul_mk, smul_zero]) ?_
    simp only [map_zero, Prod.smul_mk, smul_zero, smul_smul, ← Units.val_mul, Int.units_mul_self,
      Units.val_one, one_smul]
  · change ((p.1, p.2) - 0 : M.X (n + 1) × M.X (n + 1 + 1)) =
      (M.d n 0 + p.1, -M.d (n + 1) p.1) + (0, M.d (n + 1) p.1 + p.2)
    refine Prod.ext ?_ ?_
    · change p.1 - 0 = M.d n 0 + p.1 + 0
      simp only [sub_zero, map_zero, zero_add, add_zero]
    · change p.2 - 0 = -M.d (n + 1) p.1 + (M.d (n + 1) p.1 + p.2)
      simp only [sub_zero, neg_add_cancel_left]

/-- The total module of a short exact sequence of curved modules is coacyclic.
Catalogue: rt-def-coderived-category. -/
theorem isCoacyclic_totalization {M₁ M₂ M₃ : C.CurvedModule} (φ : M₁ ⟶ M₂) (ψ : M₂ ⟶ M₃)
    (w : ∀ n x, ψ.f n (φ.f n x) = 0)
    (hex : ∀ n, Function.Injective (φ.f n) ∧ Function.Exact (φ.f n) (ψ.f n) ∧
      Function.Surjective (ψ.f n)) :
    IsCoacyclic C (totalization φ ψ w) :=
  fun _ htot _ _ _ _ _ => htot φ ψ w hex

/-- A curved module with all graded pieces zero is coacyclic.
Catalogue: rt-def-coderived-category. -/
theorem isCoacyclic_of_subsingleton (M : C.CurvedModule) (hM : ∀ n, Subsingleton (M.X n)) :
    IsCoacyclic C M := fun _ _ _ _ _ _ hsum =>
  hsum PEmpty.{u + 1} (fun t => t.elim) (Cofan.mk M (fun t => t.elim))
    (Cofan.IsColimit.mk _ (fun _ => zeroHom _ _) (fun _ t => t.elim)
      (fun _ m _ => ClosedHom.ext (funext fun n => LinearMap.ext fun x => by
        rw [@Subsingleton.elim _ (hM n) x 0, map_zero, map_zero])))
    (fun t => t.elim)

/-- A closed map between coacyclic modules is inverted in `D^co` (its cone is coacyclic).
Catalogue: rt-def-coderived-category. -/
theorem coacyclicW_of_isCoacyclic {M N : C.CurvedModule} (φ : M ⟶ N) (hM : IsCoacyclic C M)
    (hN : IsCoacyclic C N) : coacyclicW C φ :=
  fun P h₁ h₂ h₃ h₄ h₅ h₆ => h₃ φ (hM P h₁ h₂ h₃ h₄ h₅ h₆) (hN P h₁ h₂ h₃ h₄ h₅ h₆)

/-- A homotopy `φ ∼ ψ` gives `ψ ∼ φ` (the negated homotopy). -/
lemma Homotopic.symm {M N : C.CurvedModule} {φ ψ : M ⟶ N} (h : Homotopic φ ψ) :
    Homotopic ψ φ := by
  obtain ⟨h, hact, hd⟩ := h
  refine ⟨fun n => -h n, fun i j n hij a m => ?_, fun n m => ?_⟩
  · rw [LinearMap.neg_apply, LinearMap.neg_apply, hact i j n hij a m, map_neg, smul_neg]
  · rw [LinearMap.neg_apply, LinearMap.neg_apply, map_neg, ← neg_add, ← hd n m, neg_sub]

/-- The zero curved module. -/
def zeroModule (C : CurvedDGAlgebra A) : C.CurvedModule where
  X _ := ModuleCat.of k PUnit
  act _ _ _ _ := 0
  act_assoc _ _ _ _ _ _ _ _ _ _ _ _ _ := Subsingleton.elim _ _
  act_one _ _ := Subsingleton.elim _ _
  d _ := 0
  d_act _ _ _ _ _ _ := Subsingleton.elim _ _
  d_d _ _ := Subsingleton.elim _ _

instance (n : ℤ) : Subsingleton ((zeroModule C).X n) := inferInstanceAs (Subsingleton PUnit)

/-- The cone of an identity is homotopy equivalent to the zero module. -/
lemma homotopyEquivalences_zero_cone_id (M : C.CurvedModule) :
    homotopyEquivalences C (zeroHom (zeroModule C) (cone (𝟙 M))) :=
  ⟨zeroHom _ _, ⟨fun _ => 0, fun _ _ _ _ _ _ => Subsingleton.elim _ _,
    fun _ _ => Subsingleton.elim _ _⟩, (homotopic_id_zero_cone_id M).symm⟩

/-- Contractible modules are coacyclic: the cone of `𝟙 M` is homotopy equivalent to `0`, so
`𝟙 M` is inverted in `D^co` (`D^co` is a localisation of `Ho`).
Catalogue: rt-def-coderived-category. -/
theorem coacyclicW_id (M : C.CurvedModule) : coacyclicW C (𝟙 M) :=
  fun P h₁ h₂ h₃ h₄ h₅ h₆ => h₂ _ (homotopyEquivalences_zero_cone_id M)
    (isCoacyclic_of_subsingleton (zeroModule C) (fun _ => inferInstance) P h₁ h₂ h₃ h₄ h₅ h₆)

/-- `M` is `d`-acyclic, every cocycle is a coboundary. -/
def IsDAcyclic (M : C.CurvedModule) : Prop :=
  ∀ (n : ℤ) (m : M.X (n + 1)), M.d (n + 1) m = 0 → ∃ m' : M.X n, M.d n m' = m

/-- `d`-acyclicity is invariant under homotopy equivalence. -/
lemma isDAcyclic_of_homotopyEquivalences {M N : C.CurvedModule} (φ : M ⟶ N)
    (hφ : homotopyEquivalences C φ) (hM : IsDAcyclic M) : IsDAcyclic N := by
  obtain ⟨ψ, -, h, -, hh⟩ := hφ
  intro n y hy
  obtain ⟨m', hm'⟩ := hM n (ψ.f (n + 1) y) (by rw [← ψ.f_d, hy, map_zero])
  refine ⟨φ.f n m' - h n y, ?_⟩
  have e := hh n y
  rw [hy, map_zero, add_zero] at e
  change φ.f (n + 1) (ψ.f (n + 1) y) - y = N.d n (h n y) at e
  rw [map_sub, ← φ.f_d, hm', ← e, sub_sub_cancel]

/-- `d`-acyclicity is invariant under isomorphism. -/
lemma isDAcyclic_of_iso {M N : C.CurvedModule} (e : M ≅ N) (hM : IsDAcyclic M) :
    IsDAcyclic N := by
  intro n y hy
  obtain ⟨m', hm'⟩ := hM n (e.inv.f (n + 1) y) (by rw [← e.inv.f_d, hy, map_zero])
  refine ⟨e.hom.f n m', ?_⟩
  rw [← e.hom.f_d, hm']
  exact congrArg (fun g : N ⟶ N => g.f (n + 1) y) e.inv_hom_id

/-- The cone of a map of `d`-acyclic modules is `d`-acyclic. -/
lemma isDAcyclic_cone {M N : C.CurvedModule} (φ : M ⟶ N) (hM : IsDAcyclic M)
    (hN : IsDAcyclic N) : IsDAcyclic (cone φ) := by
  intro n p hp
  have h₁ : N.d (n + 1) p.1 + φ.f (n + 1 + 1) p.2 = 0 := congrArg Prod.fst hp
  have h₂ : -M.d (n + 1 + 1) p.2 = 0 := congrArg Prod.snd hp
  rw [neg_eq_zero] at h₂
  obtain ⟨x, hx⟩ := hM (n + 1) p.2 h₂
  obtain ⟨y, hy⟩ := hN n (p.1 + φ.f (n + 1) x) (by rw [map_add, ← φ.f_d, hx, h₁])
  refine ⟨(⟨y, -x⟩ : N.X n × M.X (n + 1)), Prod.ext ?_ ?_⟩
  · change N.d n y + φ.f (n + 1) (-x) = p.1
    rw [hy, map_neg, add_neg_cancel_right]
  · change -M.d (n + 1) (-x) = p.2
    rw [map_neg, neg_neg, hx]

/-- `N` is `d`-acyclic if `M` and `cone φ` are. -/
lemma isDAcyclic_of_cone_left {M N : C.CurvedModule} (φ : M ⟶ N) (hM : IsDAcyclic M)
    (hc : IsDAcyclic (cone φ)) : IsDAcyclic N := by
  intro n y hy
  obtain ⟨q, hq⟩ := hc n (⟨y, 0⟩ : N.X (n + 1) × M.X (n + 1 + 1)) (Prod.ext
    (by change N.d (n + 1) y + φ.f (n + 1 + 1) 0 = 0; rw [hy, map_zero, add_zero])
    (by change -M.d (n + 1 + 1) 0 = 0; rw [map_zero, neg_zero]))
  have h₁ : N.d n q.1 + φ.f (n + 1) q.2 = y := congrArg Prod.fst hq
  have h₂ : -M.d (n + 1) q.2 = 0 := congrArg Prod.snd hq
  rw [neg_eq_zero] at h₂
  obtain ⟨x, hx⟩ := hM n q.2 h₂
  exact ⟨q.1 + φ.f n x, by rw [map_add, ← φ.f_d, hx, h₁]⟩

/-- `M` is `d`-acyclic if `N` and `cone φ` are. -/
lemma isDAcyclic_of_cone_right {M N : C.CurvedModule} (φ : M ⟶ N) (hN : IsDAcyclic N)
    (hc : IsDAcyclic (cone φ)) : IsDAcyclic M := by
  intro n x hx
  obtain ⟨l, rfl⟩ : ∃ l, n = l + 1 := ⟨n - 1, by omega⟩
  obtain ⟨y, hy⟩ := hN (l + 1) (φ.f (l + 1 + 1) x) (by rw [← φ.f_d, hx, map_zero])
  obtain ⟨q, hq⟩ := hc l (⟨-y, x⟩ : N.X (l + 1) × M.X (l + 1 + 1)) (Prod.ext
    (by change N.d (l + 1) (-y) + φ.f (l + 1 + 1) x = 0; rw [map_neg, hy, neg_add_cancel])
    (by change -M.d (l + 1 + 1) x = 0; rw [hx, neg_zero]))
  have h₂ : -M.d (l + 1) q.2 = x := congrArg Prod.snd hq
  exact ⟨-q.2, by rw [map_neg]; exact h₂⟩

/-- Over `(A, 0)` the total module of a short exact sequence is `d`-acyclic. -/
lemma isDAcyclic_totalization (hC : C.curvature = 0) {M₁ M₂ M₃ : C.CurvedModule}
    (φ : M₁ ⟶ M₂) (ψ : M₂ ⟶ M₃) (w : ∀ n x, ψ.f n (φ.f n x) = 0)
    (hex : ∀ n, Function.Injective (φ.f n) ∧ Function.Exact (φ.f n) (ψ.f n) ∧
      Function.Surjective (ψ.f n)) :
    IsDAcyclic (totalization φ ψ w) := by
  intro n (p : M₃.X (n + 1) × M₂.X (n + 1 + 1) × M₁.X (n + 1 + 1 + 1)) hp
  have h₁ : M₃.d (n + 1) p.1 + ψ.f (n + 1 + 1) p.2.1 = 0 := congrArg Prod.fst hp
  have h₂ : -(M₂.d (n + 1 + 1) p.2.1 + φ.f (n + 1 + 1 + 1) p.2.2) = 0 :=
    congrArg (fun q => q.2.1) hp
  have h₃ : -(-M₁.d (n + 1 + 1 + 1) p.2.2) = 0 := congrArg (fun q => q.2.2) hp
  rw [neg_eq_zero] at h₂
  obtain ⟨v, hv⟩ := (hex (n + 1)).2.2 p.1
  obtain ⟨u, hu⟩ := ((hex (n + 1 + 1)).2.1 (p.2.1 + M₂.d (n + 1) v)).1 (by
    rw [map_add, ψ.f_d, hv]; exact (add_comm _ _).trans h₁)
  have hdu : M₁.d (n + 1 + 1) u + p.2.2 = 0 := (hex (n + 1 + 1 + 1)).1 (by
    rw [map_add, φ.f_d, hu, map_add, M₂.d_d, hC, LinearMap.map_zero₂, add_zero, map_zero]
    exact h₂)
  refine ⟨(⟨0, v, -u⟩ : M₃.X n × M₂.X (n + 1) × M₁.X (n + 1 + 1)),
    Prod.ext ?_ (Prod.ext ?_ ?_)⟩
  · change M₃.d n 0 + ψ.f (n + 1) v = p.1
    rw [map_zero, zero_add, hv]
  · change -(M₂.d (n + 1) v + φ.f (n + 1 + 1) (-u)) = p.2.1
    rw [map_neg, hu]
    abel
  · change -(-M₁.d (n + 1 + 1) (-u)) = p.2.2
    rw [neg_neg, map_neg]
    exact neg_eq_of_add_eq_zero_right hdu

/-- The direct sum `⨁ₜ Y t` of curved modules, degreewise. -/
noncomputable def sumModule {T : Type u} (Y : T → C.CurvedModule) : C.CurvedModule where
  X n := ModuleCat.of k (Π₀ t, (Y t).X n)
  act i j n h := LinearMap.mk₂ k
    (fun a x => DFinsupp.mapRange.linearMap (fun t => (Y t).act i j n h a) x)
    (fun _ _ _ => DFinsupp.ext fun _ => by
      simp only [map_add, DFinsupp.mapRange.linearMap_apply, LinearMap.add_apply,
        DFinsupp.mapRange_apply, DFinsupp.coe_add, Pi.add_apply])
    (fun _ _ _ => DFinsupp.ext fun _ => by
      simp only [map_smul, DFinsupp.mapRange.linearMap_apply, LinearMap.smul_apply,
        DFinsupp.mapRange_apply, DFinsupp.coe_smul, Pi.smul_apply])
    (fun _ _ _ => map_add _ _ _) (fun _ _ _ => map_smul _ _ _)
  act_assoc i j l ij jl n h₁ h₂ h₃ h₄ a b x := DFinsupp.ext fun t => by
    simp only [DFinsupp.mapRange.linearMap_apply, LinearMap.mk₂_apply, DFinsupp.mapRange_apply,
      (Y t).act_assoc i j l ij jl n h₁ h₂ h₃ h₄]
  act_one j x := DFinsupp.ext fun t => by
    simp only [DFinsupp.mapRange.linearMap_apply, LinearMap.mk₂_apply, DFinsupp.mapRange_apply,
      (Y t).act_one]
  d n := DFinsupp.mapRange.linearMap (fun t => (Y t).d n)
  d_act i j n h a x := DFinsupp.ext fun t => by
    simp only [DFinsupp.mapRange.linearMap_apply, LinearMap.mk₂_apply, DFinsupp.mapRange_apply,
      (Y t).d_act, DFinsupp.coe_add, DFinsupp.coe_smul, Pi.add_apply, Pi.smul_apply]
  d_d n x := DFinsupp.ext fun t => by
    simp only [DFinsupp.mapRange.linearMap_apply, DFinsupp.mapRange_apply, (Y t).d_d,
      LinearMap.mk₂_apply]

open Classical in
/-- The cofan of the direct sum. -/
noncomputable def sumCofan {T : Type u} (Y : T → C.CurvedModule) : Cofan Y :=
  Cofan.mk (sumModule Y) fun t => (ClosedHom.mk
    (fun n => DFinsupp.lsingle (R := k) (M := fun t => (Y t).X n) t)
    (fun i j n h a m => by
      change DFinsupp.single t ((Y t).act i j n h a m) =
        DFinsupp.mapRange.linearMap (fun t => (Y t).act i j n h a) (DFinsupp.single t m)
      rw [DFinsupp.mapRange.linearMap_apply, DFinsupp.mapRange_single])
    (fun n m => by
      change DFinsupp.single t ((Y t).d n m) =
        DFinsupp.mapRange.linearMap (fun t => (Y t).d n) (DFinsupp.single t m)
      rw [DFinsupp.mapRange.linearMap_apply, DFinsupp.mapRange_single]) :
      ClosedHom (Y t) (sumModule Y))

open Classical in
/-- The direct sum is a coproduct in `Z⁰`. -/
noncomputable def isColimitSumCofan {T : Type u} (Y : T → C.CurvedModule) :
    IsColimit (sumCofan Y) :=
  Cofan.IsColimit.mk _
    (fun s => (ClosedHom.mk (fun n => DFinsupp.lsum ℕ (fun t => (s.inj t).f n))
      (fun i j n h a x => by
        refine LinearMap.congr_fun (DFinsupp.lhom_ext' (φ := DFinsupp.lsum ℕ
          (fun t => (s.inj t).f n) ∘ₗ (sumModule Y).act i j n h a) (ψ := s.pt.act i j n h a ∘ₗ
          DFinsupp.lsum ℕ (fun t => (s.inj t).f j)) fun t => LinearMap.ext fun y => ?_) x
        change DFinsupp.lsum ℕ (fun t => (s.inj t).f n) (DFinsupp.mapRange.linearMap
          (fun t => (Y t).act i j n h a) (DFinsupp.single t y)) =
            s.pt.act i j n h a (DFinsupp.lsum ℕ (fun t => (s.inj t).f j) (DFinsupp.single t y))
        rw [DFinsupp.mapRange.linearMap_apply, DFinsupp.mapRange_single, DFinsupp.lsum_single,
          DFinsupp.lsum_single, (s.inj t).f_act])
      (fun n x => by
        refine LinearMap.congr_fun (DFinsupp.lhom_ext' (φ := DFinsupp.lsum ℕ
          (fun t => (s.inj t).f (n + 1)) ∘ₗ (sumModule Y).d n) (ψ := s.pt.d n ∘ₗ
          DFinsupp.lsum ℕ (fun t => (s.inj t).f n)) fun t => LinearMap.ext fun y => ?_) x
        simp only [sumModule, LinearMap.coe_comp, Function.comp_apply, DFinsupp.lsingle_apply,
          DFinsupp.mapRange.linearMap_apply, DFinsupp.mapRange_single, DFinsupp.lsum_apply_apply,
          DFinsupp.sumAddHom_single, LinearMap.toAddMonoidHom_coe, (s.inj t).f_d]) :
        ClosedHom (sumModule Y) s.pt))
    (fun s t => ClosedHom.ext (funext fun n => LinearMap.ext fun y => by
      change DFinsupp.lsum ℕ (fun t => (s.inj t).f n) (DFinsupp.single t y) = (s.inj t).f n y
      rw [DFinsupp.lsum_single]))
    (fun s m hm => ClosedHom.ext (funext fun n => DFinsupp.lhom_ext' fun t =>
      LinearMap.ext fun y => by
        change m.f n (DFinsupp.single t y) = DFinsupp.lsum ℕ (fun t => (s.inj t).f n)
          (DFinsupp.single t y)
        rw [DFinsupp.lsum_single]
        exact congrArg (fun g : Y t ⟶ s.pt => g.f n y) (hm t)))

/-- A direct sum of `d`-acyclic modules is `d`-acyclic. -/
lemma isDAcyclic_sumModule {T : Type u} (Y : T → C.CurvedModule) (hY : ∀ t, IsDAcyclic (Y t)) :
    IsDAcyclic (sumModule Y) := by
  classical
  intro n (z : Π₀ t, (Y t).X (n + 1)) hz
  have hzt : ∀ t, (Y t).d (n + 1) (z t) = 0 := fun t => by
    have hz' : DFinsupp.mapRange.linearMap (fun t => (Y t).d (n + 1)) z =
      (0 : Π₀ t, (Y t).X (n + 1 + 1)) := hz
    have := DFunLike.congr_fun hz' t
    rwa [DFinsupp.mapRange.linearMap_apply, DFinsupp.mapRange_apply] at this
  let g : ∀ t, (Y t).X (n + 1) → (Y t).X n := fun t y =>
    if hy : y ≠ 0 ∧ (Y t).d (n + 1) y = 0 then Classical.choose (hY t n y hy.2) else 0
  refine ⟨DFinsupp.mapRange g (fun t => dif_neg fun hy => hy.1 rfl) z, DFinsupp.ext fun t => ?_⟩
  change (Y t).d n (g t (z t)) = z t
  by_cases h0 : z t = 0
  · have hg : g t (z t) = 0 := dif_neg fun hy => hy.1 h0
    rw [hg, map_zero, h0]
  · have hg : g t (z t) = Classical.choose (hY t n (z t) (hzt t)) := dif_pos ⟨h0, hzt t⟩
    rw [hg]
    exact Classical.choose_spec (hY t n (z t) (hzt t))

/-- Exclusion: over `(A, 0)` a coacyclic module has zero `d`-cohomology (every cocycle is a
coboundary), so `IsCoacyclic` is not every curved module (it excludes `k` in degree `0` over
`𝟙_` for `k ≠ 0`).
Catalogue: rt-def-coderived-category. -/
theorem exists_d_eq_of_isCoacyclic (hC : C.curvature = 0) {M : C.CurvedModule}
    (hM : IsCoacyclic C M) (n : ℤ) (m : M.X (n + 1)) (hm : M.d (n + 1) m = 0) :
    ∃ m' : M.X n, M.d n m' = m :=
  hM IsDAcyclic (fun φ ψ w hex => isDAcyclic_totalization hC φ ψ w hex)
    (fun φ hφ h => isDAcyclic_of_homotopyEquivalences φ hφ h)
    (fun φ h h' => isDAcyclic_cone φ h h') (fun φ h h' => isDAcyclic_of_cone_left φ h h')
    (fun φ h h' => isDAcyclic_of_cone_right φ h h')
    (fun _ Y _ hs hY => isDAcyclic_of_iso (hs.coconePointUniqueUpToIso (isColimitSumCofan Y)).symm
      (isDAcyclic_sumModule Y hY)) n m hm

end CurvedDGAlgebra

