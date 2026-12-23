import Canon.Algebra.Vertex.Moonshine
import Mathlib.LinearAlgebra.Dual.Lemmas
import Canon.Algebra.Vertex.Conformal.Basic
import Mathlib.Tactic.Module

open DirectSum TensorProduct SemiInfiniteForms

noncomputable section

namespace SemiInfiniteForms.Sanity

variable {K : Type*} [Field K]

/-- The line `K` placed in degree `0`. -/
def lineInDegreeZero (K : Type*) [Field K] : ℤ → Submodule K K := fun n => if n = 0 then ⊤ else ⊥

lemma lineInDegreeZero_eq_zero {n : ℤ} (hn : n ≠ 0) (v : lineInDegreeZero K n) : v = 0 := by
  have hv := v.2
  simp only [lineInDegreeZero, if_neg hn, Submodule.mem_bot] at hv
  exact Subtype.ext hv

lemma range_inl_lineInDegreeZero :
    LinearMap.range ((ExteriorAlgebra.ι K :
        _ →ₗ[K] SemiInfiniteForms K (fun n => lineInDegreeZero K n) 0) ∘ₗ
      LinearMap.inl K _ _) = ⊥ := by
  refine LinearMap.range_eq_bot.2 (LinearMap.ext fun f => ?_)
  have hf : f = 0 := DirectSum.ext fun i => LinearMap.ext fun v => by
    rw [lineInDegreeZero_eq_zero (Int.ne_of_lt i.2) v, map_zero, map_zero]
  subst hf
  simp

/-- For the line in degree `0`, cut at `0`, there is no semi-infinite form of charge `+1`: the
vacuum already contains `g₀^*` and there is no covector of negative degree to wedge on. -/
theorem charge_one_lineInDegreeZero :
    charge K (fun n => lineInDegreeZero K n) 0 1 = ⊥ := by
  simp only [charge, range_inl_lineInDegreeZero]
  refine le_antisymm (iSup_le fun a => iSup_le fun b => iSup_le fun h => ?_) bot_le
  have ha : a ≠ 0 := by omega
  rw [Submodule.bot_pow ha, Submodule.bot_mul]

/-- For the line in degree `0`, cut at `0`, the charge `-1` part is nonzero: it contains the
vacuum with `g₀^*` removed, `e₁ ∧ e₂ ∧ ⋯`. -/
theorem charge_neg_one_lineInDegreeZero :
    charge K (fun n => lineInDegreeZero K n) 0 (-1) ≠ ⊥ := by
  intro h
  let x : ⨁ n : {n : ℤ // 0 ≤ n}, lineInDegreeZero K n :=
    DirectSum.lof K _ (fun m : {n : ℤ // 0 ≤ n} => lineInDegreeZero K m) ⟨0, le_rfl⟩
      ⟨1, by simp [lineInDegreeZero]⟩
  have hmem : (ExteriorAlgebra.ι K :
      _ →ₗ[K] SemiInfiniteForms K (fun n => lineInDegreeZero K n) 0) (0, x) ∈
        charge K (fun n => lineInDegreeZero K n) 0 (-1) := by
    refine Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem 1
      (Submodule.mem_iSup_of_mem (by norm_num) ?_))
    rw [pow_zero, pow_one, one_mul]
    exact ⟨x, rfl⟩
  rw [h, Submodule.mem_bot, ExteriorAlgebra.ι_eq_zero_iff] at hmem
  have hx := congrArg
    (DirectSum.component K _ (fun m : {n : ℤ // 0 ≤ n} => lineInDegreeZero K m) ⟨0, le_rfl⟩)
    (Prod.ext_iff.1 hmem).2
  simp [x] at hx

/-- The Clifford relation on semi-infinite forms: `i(x) i*(φ) + i*(φ) i(x) = φ(x)` for a
homogeneous `x ∈ gₙ` and `φ ∈ gₙ^*`, on either side of the cut. -/
theorem annihilation_mul_creation_add (g : ℤ → Type*) [∀ n, AddCommGroup (g n)]
    [∀ n, Module K (g n)] (s n : ℤ) (x : g n) (φ : Module.Dual K (g n)) :
    annihilation K g s n x * creation K g s n φ + creation K g s n φ * annihilation K g s n x =
      φ x • 1 := by
  refine LinearMap.ext fun w => ?_
  by_cases h : n < s
  · simp [annihilation, creation, h, CliffordAlgebra.contractLeft_ι_mul]
  · simp [annihilation, creation, h, CliffordAlgebra.contractLeft_ι_mul]

lemma annihilation_zero (g : ℤ → Type*) [∀ n, AddCommGroup (g n)] [∀ n, Module K (g n)]
    (s n : ℤ) : annihilation K g s n 0 = 0 := by
  unfold annihilation; split_ifs <;> simp

lemma creation_zero (g : ℤ → Type*) [∀ n, AddCommGroup (g n)] [∀ n, Module K (g n)]
    (s n : ℤ) : creation K g s n 0 = 0 := by
  unfold creation; split_ifs <;> simp

end SemiInfiniteForms.Sanity

namespace SemiInfiniteComplex.Sanity

open SemiInfiniteForms.Sanity

variable {K : Type*} [Field K] {L : Type*} [LieRing L] [LieAlgebra K L] {𝓖 : ℤ → Submodule K L}
  [GradedLieAlgebra 𝓖] [∀ n, FiniteDimensional K (𝓖 n)] {s : ℤ} {V : Type*} [AddCommGroup V]
  [Module K V] [LieRingModule L V] [LieModule K L V]

/-- Coboundaries of charge `c` are cocycles of charge `c` (uses `d² = 0` and that `d` raises the
charge by exactly one), so `H^{∞/2+c}` is a quotient of cocycles by a submodule of them. -/
theorem boundaries_le_cycles (C : SemiInfiniteComplex 𝓖 s V) (c : ℤ) :
    C.boundaries c ≤ C.cycles c := by
  rintro _ ⟨w, hw, rfl⟩
  refine Submodule.mem_inf.2 ⟨C.d_d w, ?_⟩
  have h := C.d_charge (c - 1) (Submodule.mem_map_of_mem hw)
  rwa [sub_add_cancel] at h

/-- The differential commutes with the diagonal action: `d (Lie(y) w) = Lie(y) (d w)`, from
`d² = 0` and `[d, i(y)] = Lie(y)` with the graded (anti)commutator `d i + i d`. -/
theorem d_semiInfiniteDiagonal_apply (C : SemiInfiniteComplex 𝓖 s V) {n : ℤ} (y : 𝓖 n)
    (w : SemiInfiniteForms K (fun n => 𝓖 n) s ⊗[K] V) :
    C.d (semiInfiniteDiagonal 𝓖 s V C.spin y w) = semiInfiniteDiagonal 𝓖 s V C.spin y (C.d w) := by
  have h2 := (congrArg C.d (C.d_annihilation y w).symm).trans (map_add C.d _ _)
  have h3 := C.d_annihilation y (C.d w)
  rw [C.d_d, zero_add] at h2
  rw [C.d_d, map_zero, add_zero] at h3
  exact h2.trans h3

/-- The relative subcomplex is a subcomplex: `d` preserves the vectors killed by `i(y)` and
`Lie(y)` for `y ∈ 𝔥 ∩ g₀`. -/
theorem d_mem_relativeSubcomplex (C : SemiInfiniteComplex 𝓖 s V) (𝔥 : LieSubalgebra K L)
    {w : SemiInfiniteForms K (fun n => 𝓖 n) s ⊗[K] V} (hw : w ∈ C.relativeSubcomplex 𝔥) :
    C.d w ∈ C.relativeSubcomplex 𝔥 := by
  simp only [SemiInfiniteComplex.relativeSubcomplex, Submodule.mem_iInf, Submodule.mem_inf,
    LinearMap.mem_ker] at hw ⊢
  intro y hy
  obtain ⟨h1, h2⟩ := hw y hy
  have key := C.d_annihilation y w
  rw [h1, map_zero, zero_add, h2] at key
  refine ⟨key, ?_⟩
  have hd := d_semiInfiniteDiagonal_apply C y w
  rw [h2, map_zero] at hd
  exact hd.symm

omit [GradedLieAlgebra 𝓖] [∀ n, FiniteDimensional K (𝓖 n)] in
/-- The diagonal action on a pure tensor, `Lie(x) (u ⊗ v) = spin(x) u ⊗ v + u ⊗ x v`. -/
lemma semiInfiniteDiagonal_tmul
    (spin : L →ₗ[K] Module.End K (SemiInfiniteForms K (fun n => 𝓖 n) s)) (x : L)
    (u : SemiInfiniteForms K (fun n => 𝓖 n) s) (v : V) :
    semiInfiniteDiagonal 𝓖 s V spin x (u ⊗ₜ[K] v) = spin x u ⊗ₜ[K] v + u ⊗ₜ[K] ⁅x, v⁆ :=
  rfl

omit [GradedLieAlgebra 𝓖] [∀ n, FiniteDimensional K (𝓖 n)] in
/-- The anomaly law `diagonal_lie` of a given `spin` on a pure tensor reduces to the
failure of `spin` to be a representation, tensored with `v`: the cross terms cancel. -/
lemma diagonal_lie_tmul
    (spin : L →ₗ[K] Module.End K (SemiInfiniteForms K (fun n => 𝓖 n) s)) (x y : L)
    (u : SemiInfiniteForms K (fun n => 𝓖 n) s) (v : V) :
    semiInfiniteDiagonal 𝓖 s V spin x (semiInfiniteDiagonal 𝓖 s V spin y (u ⊗ₜ[K] v)) -
        semiInfiniteDiagonal 𝓖 s V spin y (semiInfiniteDiagonal 𝓖 s V spin x (u ⊗ₜ[K] v)) -
        semiInfiniteDiagonal 𝓖 s V spin ⁅x, y⁆ (u ⊗ₜ[K] v) =
      (spin x (spin y u) - spin y (spin x u) - spin ⁅x, y⁆ u) ⊗ₜ[K] v := by
  simp only [semiInfiniteDiagonal_tmul, map_add, lie_lie, sub_tmul, tmul_sub]
  abel

/-- The anomaly law `diagonal_lie` says nothing about `V`: since `V` is an honest `g`-module the
cross terms cancel, and the law is that `spin` is a representation of `g` on the forms (tensored
with `V`). The Tate cocycle of the grading cannot be cancelled by `V`. -/
theorem spin_lie_tmul (C : SemiInfiniteComplex 𝓖 s V) (x y : L)
    (u : SemiInfiniteForms K (fun n => 𝓖 n) s) (v : V) :
    (C.spin x (C.spin y u) - C.spin y (C.spin x u) - C.spin ⁅x, y⁆ u) ⊗ₜ[K] v = 0 := by
  rw [← diagonal_lie_tmul, C.diagonal_lie, sub_self]

omit [LieRingModule L V] [LieModule K L V] in
/-- Over a field, `u ⊗ v = 0` with `v ≠ 0` forces `u = 0`. -/
lemma eq_zero_of_tmul_eq_zero {M : Type*} [AddCommGroup M] [Module K M] {u : M} {v : V}
    (hv : v ≠ 0) (h : u ⊗ₜ[K] v = 0) : u = 0 := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one K hv
  have h1 := congrArg ((TensorProduct.rid K M).toLinearMap ∘ₗ f.lTensor M) h
  rwa [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
    rid_tmul, hf, one_smul, map_zero, map_zero] at h1

omit [GradedLieAlgebra 𝓖] [∀ n, FiniteDimensional K (𝓖 n)] in
/-- For `V ≠ 0` the anomaly law `diagonal_lie` is equivalent to `spin` being a representation of
`g`: the semi-infinite complex requires the Tate class of the grading to vanish, and `V` carries
no level. -/
theorem diagonal_lie_iff_spin_lie [Nontrivial V]
    (spin : L →ₗ[K] Module.End K (SemiInfiniteForms K (fun n => 𝓖 n) s)) :
    (∀ (x y : L) (w : SemiInfiniteForms K (fun n => 𝓖 n) s ⊗[K] V),
      semiInfiniteDiagonal 𝓖 s V spin x (semiInfiniteDiagonal 𝓖 s V spin y w) -
        semiInfiniteDiagonal 𝓖 s V spin y (semiInfiniteDiagonal 𝓖 s V spin x w) =
          semiInfiniteDiagonal 𝓖 s V spin ⁅x, y⁆ w) ↔
      ∀ x y : L, spin x * spin y - spin y * spin x = spin ⁅x, y⁆ := by
  constructor
  · intro h x y
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    refine LinearMap.ext fun u => sub_eq_zero.1 (eq_zero_of_tmul_eq_zero (K := K)
      (u := spin x (spin y u) - spin y (spin x u) - spin ⁅x, y⁆ u) hv ?_)
    rw [← diagonal_lie_tmul, h, sub_self]
  · intro h x y w
    rw [← sub_eq_zero]
    induction w using TensorProduct.induction_on with
    | zero => simp only [map_zero, sub_self]
    | tmul u v =>
      have hu : spin x (spin y u) - spin y (spin x u) = spin ⁅x, y⁆ u :=
        LinearMap.congr_fun (h x y) u
      rw [diagonal_lie_tmul, hu, sub_self, zero_tmul]
    | add w₁ w₂ h₁ h₂ =>
      simp only [map_add]
      rw [add_sub_add_comm, add_sub_add_comm, h₁, h₂, add_zero]

/-- If `L = 0`, a semi-infinite complex has no nonzero cocycle outside charge `0`. -/
lemma cycles_eq_bot_of_subsingleton [Subsingleton L] (C : SemiInfiniteComplex 𝓖 s V)
    {c : ℤ} (hc : c ≠ 0) : C.cycles c = ⊥ := by
  have h1 : LinearMap.range ((ExteriorAlgebra.ι K :
      _ →ₗ[K] SemiInfiniteForms K (fun n => 𝓖 n) s) ∘ₗ LinearMap.inl K _ _) = ⊥ := by
    refine LinearMap.range_eq_bot.2 (LinearMap.ext fun f => ?_)
    have hf : f = 0 := DirectSum.ext fun i => LinearMap.ext fun v => by
      rw [Subsingleton.elim v 0, map_zero, map_zero]
    subst hf
    simp
  have h2 : LinearMap.range ((ExteriorAlgebra.ι K :
      _ →ₗ[K] SemiInfiniteForms K (fun n => 𝓖 n) s) ∘ₗ LinearMap.inr K _ _) = ⊥ := by
    refine LinearMap.range_eq_bot.2 (LinearMap.ext fun f => ?_)
    have hf : f = 0 := DirectSum.ext fun _ => Subsingleton.elim _ _
    subst hf
    simp
  have hch : charge K (fun n => 𝓖 n) s c = ⊥ := by
    simp only [charge, h1, h2]
    refine le_antisymm (iSup_le fun a => iSup_le fun b => iSup_le fun h => ?_) bot_le
    by_cases ha : a = 0
    · have hb : b ≠ 0 := by omega
      rw [Submodule.bot_pow hb, Submodule.mul_bot]
    · rw [Submodule.bot_pow ha, Submodule.bot_mul]
  have hz : ∀ x ∈ C.cycles c, x = 0 := by
    intro x hx'
    have hx := (Submodule.mem_inf.1 hx').2
    rw [semiInfiniteComplexCharge, hch] at hx
    obtain ⟨t, ht⟩ := hx
    have hsub : (⊥ : Submodule K (SemiInfiniteForms K (fun n => 𝓖 n) s)).subtype = 0 :=
      LinearMap.ext fun u => by simpa using (Submodule.mem_bot K).1 u.2
    rw [hsub, LinearMap.rTensor_zero, LinearMap.zero_apply] at ht
    exact ht.symm
  exact eq_bot_iff.2 fun x hx => (Submodule.mem_bot K).2 (hz x hx)

instance : Subsingleton (⊥ : LieSubalgebra K L) :=
  ⟨fun a b => Subtype.ext <| by
    rw [(LieSubalgebra.mem_bot _).1 a.2, (LieSubalgebra.mem_bot _).1 b.2]⟩

variable (K L) in
/-- The zero grading of the zero Lie algebra `⊥ ≤ L`. -/
abbrev zeroPiece : ℤ → Submodule K (⊥ : LieSubalgebra K L) := fun _ => ⊥

instance : GradedLieAlgebra (zeroPiece K L) where
  bracket_mem := fun ⦃_ _⦄ {x y} _ _ => by rw [Subsingleton.elim ⁅x, y⁆ 0]; exact zero_mem _
  decompose' _ := 0
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := DirectSum.ext fun _ => Subsingleton.elim _ _

/-- The zero semi-infinite complex of the zero Lie algebra. -/
def zeroComplex (s : ℤ) (V : Type*) [AddCommGroup V] [Module K V]
    [LieRingModule (⊥ : LieSubalgebra K L) V] [LieModule K (⊥ : LieSubalgebra K L) V] :
    SemiInfiniteComplex (zeroPiece K L) s V where
  spin := 0
  spin_annihilation x y := by
    simp [Subsingleton.elim y 0, annihilation_zero]
  spin_creation x φ := by
    have : -(φ ∘ₗ GradedLieAlgebra.adRestrict (zeroPiece K L) x _) = 0 :=
      LinearMap.ext fun v => by simp [Subsingleton.elim v 0]
    simp [this, creation_zero]
  diagonal_lie x y w := by
    simp [semiInfiniteDiagonal, Subsingleton.elim x 0, Subsingleton.elim y 0]
  d := 0
  d_d _ := rfl
  d_annihilation y w := by
    simp [semiInfiniteDiagonal, Subsingleton.elim y 0]
  d_charge _ := by
    rintro _ ⟨w, _, rfl⟩
    exact zero_mem _

/-- For the zero Lie algebra a semi-infinite complex exists, and every such complex has no
nonzero cocycle outside charge `0` (all forms are multiples of the vacuum). -/
theorem cycles_zeroPiece (s : ℤ) (V : Type*) [AddCommGroup V] [Module K V]
    [LieRingModule (⊥ : LieSubalgebra K L) V] [LieModule K (⊥ : LieSubalgebra K L) V] :
    Nonempty (SemiInfiniteComplex (zeroPiece K L) s V) ∧
      ∀ (C : SemiInfiniteComplex (zeroPiece K L) s V) (c : ℤ), c ≠ 0 → C.cycles c = ⊥ :=
  ⟨⟨zeroComplex s V⟩, fun C _ hc => cycles_eq_bot_of_subsingleton C hc⟩

/-- With no nonzero cocycle in charge `c`, `H^{∞/2+c}` is zero. -/
lemma subsingleton_cohomology_of_cycles_eq_bot (C : SemiInfiniteComplex 𝓖 s V) {c : ℤ}
    (h : C.cycles c = ⊥) : Subsingleton (C.cohomology c) := by
  have hm : (C.cycles c).map (C.boundaries c).mkQ = ⊥ := by rw [h, Submodule.map_bot]
  refine ⟨fun a b => Subtype.ext ?_⟩
  rw [(Submodule.eq_bot_iff _).1 hm a.1 a.2, (Submodule.eq_bot_iff _).1 hm b.1 b.2]

/-- If every charge-`c` cocycle is a coboundary, `H^{∞/2+c}` is zero. -/
lemma subsingleton_cohomology_of_cycles_le_boundaries (C : SemiInfiniteComplex 𝓖 s V) {c : ℤ}
    (h : C.cycles c ≤ C.boundaries c) : Subsingleton (C.cohomology c) := by
  have hm : (C.cycles c).map (C.boundaries c).mkQ = ⊥ :=
    eq_bot_iff.2 ((Submodule.map_mono h).trans (Submodule.mkQ_map_self _).le)
  refine ⟨fun a b => Subtype.ext ?_⟩
  rw [(Submodule.eq_bot_iff _).1 hm a.1 a.2, (Submodule.eq_bot_iff _).1 hm b.1 b.2]

variable (K) in
/-- The one-dimensional abelian Lie algebra over `K`. -/
def Line : Type _ := K

instance : AddCommGroup (Line K) := inferInstanceAs (AddCommGroup K)

instance : Module K (Line K) := inferInstanceAs (Module K K)

instance : LieRing (Line K) where
  bracket _ _ := 0
  add_lie _ _ _ := (add_zero _).symm
  lie_add _ _ _ := (add_zero _).symm
  lie_self _ := rfl
  leibniz_lie _ _ _ := (add_zero _).symm

instance : FiniteDimensional K (Line K) := inferInstanceAs (FiniteDimensional K K)

instance : LieAlgebra K (Line K) where
  lie_smul t _ _ := (smul_zero t).symm

variable (K) in
/-- The coordinate of the line. -/
def Line.val : Line K →ₗ[K] K := LinearMap.id

variable (K) in
/-- The line placed in degree `0`. -/
def linePiece : ℤ → Submodule K (Line K) := fun n => if n = 0 then ⊤ else ⊥

lemma linePiece_eq_zero {n : ℤ} (hn : n ≠ 0) (v : linePiece K n) : v = 0 := by
  have hv := v.2
  simp only [linePiece, if_neg hn, Submodule.mem_bot] at hv
  exact Subtype.ext hv

instance : GradedLieAlgebra (linePiece K) where
  bracket_mem := fun ⦃_ _⦄ {_ _} _ _ => zero_mem _
  decompose' x := DirectSum.of (fun n => linePiece K n) 0 ⟨x, by simp [linePiece]⟩
  left_inv x := by simp [DirectSum.coeAddMonoidHom_of]
  right_inv d := by
    have hd : d = DirectSum.of (fun n => linePiece K n) 0 (d 0) := by
      refine DirectSum.ext fun i => ?_
      by_cases hi : i = 0
      · subst hi; simp
      · exact (linePiece_eq_zero hi _).trans (linePiece_eq_zero hi _).symm
    generalize d 0 = y at hd
    subst hd
    simp [DirectSum.coeAddMonoidHom_of]

variable (K) in
/-- The character `K_χ` of the line `K`, `χ = id`: `x` acts on `v` by `x * v`. -/
def Character : Type _ := K

instance : AddCommGroup (Character K) := inferInstanceAs (AddCommGroup K)

instance : Module K (Character K) := inferInstanceAs (Module K K)

instance : LieRingModule (Line K) (Character K) where
  bracket x v := Line.val K x • v
  add_lie x y v := by
    change Line.val K (x + y) • v = Line.val K x • v + Line.val K y • v
    rw [map_add, add_smul]
  lie_add x v w := smul_add (Line.val K x) v w
  leibniz_lie x y v := by
    change Line.val K x • Line.val K y • v = (0 : K) • v + Line.val K y • Line.val K x • v
    rw [zero_smul, zero_add, smul_smul, smul_smul, mul_comm]

instance : LieModule K (Line K) (Character K) where
  smul_lie t x v := by
    change Line.val K (t • x) • v = t • Line.val K x • v
    rw [map_smul, smul_eq_mul, mul_smul]
  lie_smul t x v := by
    change Line.val K x • t • v = t • Line.val K x • v
    rw [smul_smul, smul_smul, mul_comm]

lemma toEnd_character (x : Line K) :
    LieModule.toEnd K (Line K) (Character K) x = Line.val K x • LinearMap.id :=
  LinearMap.ext fun _ => rfl

lemma range_inr_linePiece :
    LinearMap.range ((ExteriorAlgebra.ι K :
        _ →ₗ[K] SemiInfiniteForms K (fun n => linePiece K n) 1) ∘ₗ
      LinearMap.inr K _ _) = ⊥ := by
  refine LinearMap.range_eq_bot.2 (LinearMap.ext fun f => ?_)
  have hf : f = 0 := DirectSum.ext fun i => by
    rw [linePiece_eq_zero (by have := i.2; omega) (f i)]; rfl
  subst hf
  simp

/-- For the line in degree `0`, cut at `1`, the charge-`0` forms are the scalars. -/
lemma charge_zero_le_one_linePiece :
    charge K (fun n => linePiece K n) 1 0 ≤ 1 := by
  simp only [charge, range_inr_linePiece]
  refine iSup_le fun a => iSup_le fun b => iSup_le fun h => ?_
  by_cases hb : b = 0
  · have ha : a = 0 := by omega
    subst ha hb
    rw [pow_zero, pow_zero, one_mul]
  · rw [Submodule.bot_pow hb, Submodule.mul_bot]
    exact bot_le

lemma one_mem_charge_zero_linePiece :
    (1 : SemiInfiniteForms K (fun n => linePiece K n) 1) ∈
      charge K (fun n => linePiece K n) 1 0 := by
  refine Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem 0
    (Submodule.mem_iSup_of_mem (by simp) ?_))
  rw [pow_zero, pow_zero, one_mul]
  exact Submodule.one_le.mp le_rfl

/-- `i(y)` kills the charge-`0` forms of the line in degree `0`, cut at `1`. -/
lemma annihilation_comp_charge_zero (y : linePiece K 0) :
    annihilation K (fun n => linePiece K n) 1 0 y ∘ₗ
      (charge K (fun n => linePiece K n) 1 0).subtype = 0 := by
  refine LinearMap.ext fun u => ?_
  obtain ⟨t, ht⟩ := Submodule.mem_one.1 (charge_zero_le_one_linePiece u.2)
  rw [LinearMap.comp_apply, Submodule.subtype_apply, ← ht, annihilation, dif_pos (by norm_num),
    CliffordAlgebra.contractLeft_algebraMap, LinearMap.zero_apply]

/-- The complex on the line with coefficients in `K_χ` for the semi-infinite structure
`spin = -χ` and `d = 0`. -/
def shiftedSpin : Line K →ₗ[K] Module.End K (SemiInfiniteForms K (fun n => linePiece K n) 1) :=
  -(Line.val K).smulRight 1

lemma shiftedSpin_apply (x : Line K) :
    shiftedSpin x = -(Line.val K x • (1 : Module.End K
      (SemiInfiniteForms K (fun n => linePiece K n) 1))) :=
  rfl

lemma adRestrict_linePiece {m : ℤ} (x : linePiece K m) (n : ℤ)
    (y : linePiece K n) : GradedLieAlgebra.adRestrict (linePiece K) x n y = 0 :=
  rfl

lemma diagonal_shiftedSpin (x : Line K)
    (w : SemiInfiniteForms K (fun n => linePiece K n) 1 ⊗[K] Character K) :
    semiInfiniteDiagonal (linePiece K) 1 (Character K) shiftedSpin x w = 0 := by
  induction w using TensorProduct.induction_on with
  | zero => rw [map_zero]
  | tmul u v =>
    change (shiftedSpin x).rTensor (Character K) (u ⊗ₜ v) +
      (LieModule.toEnd K (Line K) (Character K) x).lTensor _ (u ⊗ₜ v) = 0
    rw [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, toEnd_character, LinearMap.smul_apply,
      LinearMap.id_apply, TensorProduct.tmul_smul]
    change (-(Line.val K x • u)) ⊗ₜ v + Line.val K x • (u ⊗ₜ v) = 0
    rw [TensorProduct.neg_tmul, TensorProduct.smul_tmul', neg_add_cancel]
  | add w₁ w₂ h₁ h₂ => rw [map_add, h₁, h₂, add_zero]

lemma shiftedSpin_annihilation {m n : ℤ} (x : linePiece K m) (y : linePiece K n) :
    shiftedSpin (K := K) x * annihilation K (fun n => linePiece K n) 1 n y -
        annihilation K (fun n => linePiece K n) 1 n y * shiftedSpin (K := K) x =
      annihilation K (fun n => linePiece K n) 1 (m + n)
        (GradedLieAlgebra.adRestrict (linePiece K) x n y) := by
  rw [adRestrict_linePiece, annihilation_zero]
  refine LinearMap.ext fun u => ?_
  simp only [LinearMap.sub_apply, Module.End.mul_apply, shiftedSpin_apply, LinearMap.neg_apply,
    LinearMap.smul_apply, Module.End.one_apply, map_neg, map_smul, sub_neg_eq_add,
    neg_add_cancel, LinearMap.zero_apply]

lemma shiftedSpin_creation {m n : ℤ} (x : linePiece K m)
    (φ : Module.Dual K (linePiece K (m + n))) :
    shiftedSpin (K := K) x * creation K (fun n => linePiece K n) 1 (m + n) φ -
        creation K (fun n => linePiece K n) 1 (m + n) φ * shiftedSpin (K := K) x =
      creation K (fun n => linePiece K n) 1 n
        (-(φ ∘ₗ GradedLieAlgebra.adRestrict (linePiece K) x n)) := by
  have : -(φ ∘ₗ GradedLieAlgebra.adRestrict (linePiece K) x n) = 0 :=
    LinearMap.ext fun v => by
      rw [LinearMap.neg_apply, LinearMap.comp_apply, adRestrict_linePiece, map_zero,
        neg_zero, LinearMap.zero_apply]
  rw [this, creation_zero]
  refine LinearMap.ext fun u => ?_
  simp only [LinearMap.sub_apply, Module.End.mul_apply, shiftedSpin_apply, LinearMap.neg_apply,
    LinearMap.smul_apply, Module.End.one_apply, map_neg, map_smul, sub_neg_eq_add,
    neg_add_cancel, LinearMap.zero_apply]

lemma zero_annihilation_shiftedSpin {n : ℤ} (y : linePiece K n)
    (w : SemiInfiniteForms K (fun n => linePiece K n) 1 ⊗[K] Character K) :
    (0 : Module.End K (SemiInfiniteForms K (fun n => linePiece K n) 1 ⊗[K] Character K))
        ((annihilation K (fun n => linePiece K n) 1 n y).rTensor (Character K) w) +
      (annihilation K (fun n => linePiece K n) 1 n y).rTensor (Character K)
        ((0 : Module.End K (SemiInfiniteForms K (fun n => linePiece K n) 1 ⊗[K] Character K)) w) =
      semiInfiniteDiagonal (linePiece K) 1 (Character K) shiftedSpin y w := by
  rw [diagonal_shiftedSpin]
  change (0 : SemiInfiniteForms K (fun n => linePiece K n) 1 ⊗[K] Character K) + _ = 0
  rw [zero_add]
  exact map_zero _

/-- The semi-infinite complex of the line in degree `0`, cut at `1`, with coefficients in
`K_χ`, for the semi-infinite structure `spin = -χ` (a character shift of the canonical `spin = 0`)
and `d = 0`. -/
def shiftedComplex : SemiInfiniteComplex (linePiece K) 1 (Character K) where
  spin := shiftedSpin
  spin_annihilation := shiftedSpin_annihilation
  spin_creation := shiftedSpin_creation
  diagonal_lie x y w := by
    simp only [diagonal_shiftedSpin, map_zero, sub_self]
  d := 0
  d_d _ := rfl
  d_annihilation := zero_annihilation_shiftedSpin
  d_charge _ := by
    rintro _ ⟨w, _, rfl⟩
    exact zero_mem _

/-- The unit `1 ∈ g₀` of the line. -/
def lineOne : linePiece K 0 :=
  ⟨show Line K from (1 : K), by rw [linePiece, if_pos rfl]; exact Submodule.mem_top⟩

lemma lineOne_val : Line.val K (lineOne (K := K) : Line K) = 1 := rfl

/-- The coordinate `φ₀ ∈ g₀^*` of the line. -/
def coordinate : Module.Dual K (linePiece K 0) := Line.val K ∘ₗ (linePiece K 0).subtype

/-- Wedging the coordinate, `i*(φ₀)`, on the forms of the line cut at `1`. -/
abbrev wedgeCoordinate : Module.End K (SemiInfiniteForms K (fun n => linePiece K n) 1) :=
  creation K (fun n => linePiece K n) 1 0 coordinate

lemma wedgeCoordinate_apply (u : SemiInfiniteForms K (fun n => linePiece K n) 1) :
    wedgeCoordinate u = ExteriorAlgebra.ι K
      (DirectSum.lof K {n : ℤ // n < 1} (fun m => Module.Dual K (linePiece K m))
        ⟨0, by norm_num⟩ coordinate, (0 : ⨁ m : {n : ℤ // 1 ≤ n}, linePiece K m)) * u := by
  simp [creation]

lemma wedgeCoordinate_wedgeCoordinate (u : SemiInfiniteForms K (fun n => linePiece K n) 1) :
    wedgeCoordinate (wedgeCoordinate u) = 0 := by
  rw [wedgeCoordinate_apply, wedgeCoordinate_apply, ← mul_assoc, ExteriorAlgebra.ι_sq_zero,
    zero_mul]

lemma wedgeCoordinate_mem_charge {c : ℤ} {u : SemiInfiniteForms K (fun n => linePiece K n) 1}
    (hu : u ∈ charge K (fun n => linePiece K n) 1 c) :
    wedgeCoordinate u ∈ charge K (fun n => linePiece K n) 1 (c + 1) := by
  have hle : charge K (fun n => linePiece K n) 1 c ≤
      (charge K (fun n => linePiece K n) 1 (c + 1)).comap wedgeCoordinate := by
    refine iSup_le fun a => iSup_le fun b => iSup_le fun h => ?_
    intro v hv
    rw [Submodule.mem_comap, wedgeCoordinate_apply]
    refine Submodule.mem_iSup_of_mem (a + 1) (Submodule.mem_iSup_of_mem b
      (Submodule.mem_iSup_of_mem (by push_cast; omega) ?_))
    rw [pow_succ', mul_assoc]
    exact Submodule.mul_mem_mul ⟨_, rfl⟩ hv
  exact hle hu

/-- The Clifford relation for the coordinate, `i*(φ₀) i(y) + i(y) i*(φ₀) = y`. -/
lemma wedgeCoordinate_annihilation (y : linePiece K 0)
    (u : SemiInfiniteForms K (fun n => linePiece K n) 1) :
    wedgeCoordinate (annihilation K (fun n => linePiece K n) 1 0 y u) +
      annihilation K (fun n => linePiece K n) 1 0 y (wedgeCoordinate u) =
        Line.val K (y : Line K) • u := by
  have := LinearMap.congr_fun
    (annihilation_mul_creation_add (K := K) (fun n => linePiece K n) 1 0 y coordinate) u
  rw [LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply, LinearMap.smul_apply,
    Module.End.one_apply] at this
  rw [add_comm]
  exact this

/-- The Chevalley–Eilenberg differential `d = i*(φ₀) ⊗ 1` of the line with coefficients
in `K_χ`. -/
abbrev lineD : Module.End K (SemiInfiniteForms K (fun n => linePiece K n) 1 ⊗[K] Character K) :=
  (wedgeCoordinate (K := K)).rTensor (Character K)

lemma lineD_lineD (w : SemiInfiniteForms K (fun n => linePiece K n) 1 ⊗[K] Character K) :
    lineD (lineD w) = 0 := by
  induction w using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | tmul u v =>
    rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, wedgeCoordinate_wedgeCoordinate,
      TensorProduct.zero_tmul]
  | add w₁ w₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, add_zero]

/-- For `spin = 0` the diagonal action of the line on `Λ^{∞/2} ⊗ K_χ` is `χ`. -/
lemma diagonal_line (y : Line K)
    (w : SemiInfiniteForms K (fun n => linePiece K n) 1 ⊗[K] Character K) :
    semiInfiniteDiagonal (linePiece K) 1 (Character K) 0 y w = Line.val K y • w := by
  induction w using TensorProduct.induction_on with
  | zero => rw [map_zero, smul_zero]
  | tmul u v =>
    rw [semiInfiniteDiagonal_tmul, LinearMap.zero_apply, LinearMap.zero_apply,
      TensorProduct.zero_tmul, zero_add]
    exact TensorProduct.tmul_smul (Line.val K y) u v
  | add w₁ w₂ h₁ h₂ => rw [map_add, h₁, h₂, smul_add]

omit [Field K] in
/-- Anticommutation relations tensor up: `{f, a} = c` on `M` gives
`{f ⊗ 1, a ⊗ 1} = c` on `M ⊗ N`. -/
lemma rTensor_anticomm {R : Type*} [CommRing R] {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f a : Module.End R M) (c : R)
    (h : ∀ u, f (a u) + a (f u) = c • u) (w : M ⊗[R] N) :
    f.rTensor N (a.rTensor N w) + a.rTensor N (f.rTensor N w) = c • w := by
  induction w using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero, add_zero, smul_zero]
  | tmul u v =>
    rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
      LinearMap.rTensor_tmul, ← TensorProduct.add_tmul, h, TensorProduct.smul_tmul']
  | add w₁ w₂ h₁ h₂ =>
    rw [map_add, map_add, map_add, map_add, add_add_add_comm, h₁, h₂, smul_add]

lemma lineD_annihilation {n : ℤ} (y : linePiece K n)
    (w : SemiInfiniteForms K (fun n => linePiece K n) 1 ⊗[K] Character K) :
    lineD ((annihilation K (fun n => linePiece K n) 1 n y).rTensor (Character K) w) +
      (annihilation K (fun n => linePiece K n) 1 n y).rTensor (Character K) (lineD w) =
        semiInfiniteDiagonal (linePiece K) 1 (Character K) 0 y w := by
  rw [diagonal_line]
  by_cases hn : n = 0
  · subst hn
    exact rTensor_anticomm _ _ _ (wedgeCoordinate_annihilation y) w
  · rw [linePiece_eq_zero hn y, annihilation_zero, LinearMap.rTensor_zero,
      LinearMap.zero_apply, map_zero, LinearMap.zero_apply, add_zero, ZeroMemClass.coe_zero,
      map_zero, zero_smul]

lemma lineD_charge (c : ℤ) :
    (semiInfiniteComplexCharge (linePiece K) 1 (Character K) c).map lineD ≤
      semiInfiniteComplexCharge (linePiece K) 1 (Character K) (c + 1) := by
  rintro _ ⟨w, ⟨t, rfl⟩, rfl⟩
  refine ⟨((LinearMap.codRestrict _ (wedgeCoordinate ∘ₗ
    (charge K (fun n => linePiece K n) 1 c).subtype)
      fun u => wedgeCoordinate_mem_charge u.2)).rTensor (Character K) t, ?_⟩
  rw [← LinearMap.rTensor_comp_apply, LinearMap.subtype_comp_codRestrict,
    LinearMap.rTensor_comp_apply]

lemma neg_comp_adRestrict_linePiece {m n : ℤ} (x : linePiece K m)
    (φ : Module.Dual K (linePiece K (m + n))) :
    -(φ ∘ₗ GradedLieAlgebra.adRestrict (linePiece K) x n) = 0 :=
  LinearMap.ext fun v => by
    rw [LinearMap.neg_apply, LinearMap.comp_apply, adRestrict_linePiece, map_zero, neg_zero,
      LinearMap.zero_apply]

omit [Field K] in
/-- Scalars commute, `a • b • w - b • a • w = 0 • w`. -/
lemma smul_smul_sub_smul_smul {R W : Type*} [CommRing R] [AddCommGroup W] [Module R W] (a b : R)
    (w : W) : a • b • w - b • a • w = (0 : R) • w := by
  rw [smul_smul, smul_smul, mul_comm, sub_self, zero_smul]

lemma diagonal_lie_line (x y : Line K)
    (w : SemiInfiniteForms K (fun n => linePiece K n) 1 ⊗[K] Character K) :
    semiInfiniteDiagonal (linePiece K) 1 (Character K) 0 x
        (semiInfiniteDiagonal (linePiece K) 1 (Character K) 0 y w) -
      semiInfiniteDiagonal (linePiece K) 1 (Character K) 0 y
        (semiInfiniteDiagonal (linePiece K) 1 (Character K) 0 x w) =
        semiInfiniteDiagonal (linePiece K) 1 (Character K) 0 ⁅x, y⁆ w := by
  rw [diagonal_line, diagonal_line, diagonal_line, diagonal_line, diagonal_line]
  exact smul_smul_sub_smul_smul _ _ w

lemma zero_annihilation_line {m n : ℤ} (x : linePiece K m) (y : linePiece K n) :
    (0 : Line K →ₗ[K] Module.End K (SemiInfiniteForms K (fun n => linePiece K n) 1)) x *
        annihilation K (fun n => linePiece K n) 1 n y -
      annihilation K (fun n => linePiece K n) 1 n y *
        (0 : Line K →ₗ[K] Module.End K (SemiInfiniteForms K (fun n => linePiece K n) 1)) x =
      annihilation K (fun n => linePiece K n) 1 (m + n)
        (GradedLieAlgebra.adRestrict (linePiece K) x n y) := by
  rw [adRestrict_linePiece, annihilation_zero, LinearMap.zero_apply, zero_mul, mul_zero,
    sub_zero]

lemma zero_creation_line {m n : ℤ} (x : linePiece K m)
    (φ : Module.Dual K (linePiece K (m + n))) :
    (0 : Line K →ₗ[K] Module.End K (SemiInfiniteForms K (fun n => linePiece K n) 1)) x *
        creation K (fun n => linePiece K n) 1 (m + n) φ -
      creation K (fun n => linePiece K n) 1 (m + n) φ *
        (0 : Line K →ₗ[K] Module.End K (SemiInfiniteForms K (fun n => linePiece K n) 1)) x =
      creation K (fun n => linePiece K n) 1 n
        (-(φ ∘ₗ GradedLieAlgebra.adRestrict (linePiece K) x n)) := by
  rw [neg_comp_adRestrict_linePiece, creation_zero, LinearMap.zero_apply, zero_mul, mul_zero,
    sub_zero]

/-- The Chevalley–Eilenberg complex of the line in degree `0`, cut at `1`, with
coefficients in `K_χ`, for the canonical structure `spin = 0`: `d = i*(φ₀) ⊗ 1` (a port of the
witness `QT.Witnesses.Algebra.Vertex.Moonshine.lineComplex` to the types of this file). -/
def lineComplex : SemiInfiniteComplex (linePiece K) 1 (Character K) where
  spin := 0
  spin_annihilation := zero_annihilation_line
  spin_creation := zero_creation_line
  diagonal_lie := diagonal_lie_line
  d := lineD
  d_d := lineD_lineD
  d_annihilation := lineD_annihilation
  d_charge := lineD_charge

/-- The differential of `lineComplex` is nonzero: it sends `1 ⊗ 1` to `φ₀ ⊗ 1 ≠ 0`. -/
lemma lineComplex_d_ne_zero : (lineComplex (K := K)).d ≠ 0 := by
  intro h
  let one : Character K := (1 : K)
  let e : Character K →ₗ[K] K := (LinearEquiv.refl K K : Character K ≃ₗ[K] K).toLinearMap
  have h1 := congrArg
    ((TensorProduct.rid K (SemiInfiniteForms K (fun n => linePiece K n) 1)).toLinearMap ∘ₗ
      e.lTensor _)
    (LinearMap.congr_fun h ((1 : SemiInfiniteForms K (fun n => linePiece K n) 1) ⊗ₜ[K] one))
  simp only [LinearMap.zero_apply, map_zero] at h1
  change (TensorProduct.rid K (SemiInfiniteForms K (fun n => linePiece K n) 1))
    ((wedgeCoordinate 1) ⊗ₜ[K] (1 : K)) = 0 at h1
  rw [TensorProduct.rid_tmul, one_smul, wedgeCoordinate_apply, mul_one,
    ExteriorAlgebra.ι_eq_zero_iff] at h1
  have h2 := congrArg (fun p => DirectSum.component K {n : ℤ // n < 1}
    (fun m => Module.Dual K (linePiece K m)) ⟨0, by norm_num⟩ p.1 lineOne) h1
  simp only [DirectSum.lof_eq_of, Prod.fst_zero, map_zero, LinearMap.zero_apply] at h2
  exact one_ne_zero (α := K) h2

/-- The antecedent is met: on the line in degree `0`, cut at `1`, with coefficients in
`K_χ`, there is a semi-infinite complex with the canonical structure `spin = 0`, and its
differential (Chevalley–Eilenberg, `d = i*(φ₀) ⊗ 1`) is nonzero. -/
theorem exists_spin_zero_line_character :
    ∃ C : SemiInfiniteComplex (linePiece K) 1 (Character K), C.spin = 0 ∧ C.d ≠ 0 :=
  ⟨lineComplex, rfl, lineComplex_d_ne_zero⟩

/-- A contraction removes one wedged vector. -/
lemma contractLeft_mem_pow {M : Type*} [AddCommGroup M] [Module K M]
    (R : Submodule K (ExteriorAlgebra K M)) (hR : ∀ r ∈ R, ∃ m, ExteriorAlgebra.ι K m = r)
    (δ : Module.Dual K M) (a : ℕ) {u : ExteriorAlgebra K M} (hu : u ∈ R ^ (a + 1)) :
    CliffordAlgebra.contractLeft (Q := 0) δ u ∈ R ^ a := by
  induction a generalizing u with
  | zero =>
    rw [zero_add, pow_one] at hu
    obtain ⟨m, rfl⟩ := hR u hu
    rw [pow_zero]
    exact Submodule.mem_one.2 ⟨_, (CliffordAlgebra.contractLeft_ι _ _ _).symm⟩
  | succ a ih =>
    rw [pow_succ'] at hu
    refine Submodule.mul_induction_on hu (fun r hr m hm => ?_) (fun x y hx hy => ?_)
    · obtain ⟨x, rfl⟩ := hR r hr
      rw [CliffordAlgebra.contractLeft_ι_mul]
      refine sub_mem (Submodule.smul_mem _ _ hm) ?_
      rw [pow_succ']
      exact Submodule.mul_mem_mul hr (ih hm)
    · rw [map_add]
      exact add_mem hx hy

/-- With nothing above the cut, `i(y)` for `y` below the cut lowers the charge by one. -/
lemma annihilation_mem_charge_of_range_inr (g : ℤ → Type*) [∀ n, AddCommGroup (g n)]
    [∀ n, Module K (g n)] (s : ℤ)
    (hg : LinearMap.range ((ExteriorAlgebra.ι K : _ →ₗ[K] SemiInfiniteForms K g s) ∘ₗ
      LinearMap.inr K _ _) = ⊥) {n : ℤ} (hn : n < s) (y : g n) {c : ℤ}
    {u : SemiInfiniteForms K g s} (hu : u ∈ charge K g s c) :
    annihilation K g s n y u ∈ charge K g s (c - 1) := by
  have hle : charge K g s c ≤ (charge K g s (c - 1)).comap (annihilation K g s n y) := by
    refine iSup_le fun a => iSup_le fun b => iSup_le fun h => ?_
    rw [hg]
    by_cases hb : b = 0
    · subst hb
      rw [pow_zero, mul_one]
      intro v hv
      rw [Submodule.mem_comap, annihilation, dif_pos hn]
      cases a with
      | zero =>
        rw [pow_zero] at hv
        obtain ⟨t, rfl⟩ := Submodule.mem_one.1 hv
        rw [CliffordAlgebra.contractLeft_algebraMap]
        exact zero_mem _
      | succ a =>
        refine Submodule.mem_iSup_of_mem a (Submodule.mem_iSup_of_mem 0
          (Submodule.mem_iSup_of_mem (by push_cast at h ⊢; omega) ?_))
        rw [pow_zero, mul_one]
        refine contractLeft_mem_pow _ ?_ _ a hv
        rintro _ ⟨x, rfl⟩
        exact ⟨_, rfl⟩
    · rw [Submodule.bot_pow hb, Submodule.mul_bot]
      exact bot_le
  exact Submodule.mem_comap.1 (hle hu)

/-- On the line in degree `0`, cut at `1`, `i(y)` lowers the charge by one. -/
lemma annihilation_mem_charge_linePiece (y : linePiece K 0) {c : ℤ}
    {u : SemiInfiniteForms K (fun n => linePiece K n) 1}
    (hu : u ∈ charge K (fun n => linePiece K n) 1 c) :
    annihilation K (fun n => linePiece K n) 1 0 y u ∈
      charge K (fun n => linePiece K n) 1 (c - 1) :=
  annihilation_mem_charge_of_range_inr (fun n => linePiece K n) 1 range_inr_linePiece
    (by norm_num) y hu

lemma annihilation_rTensor_mem (y : linePiece K 0) {c : ℤ}
    {w : SemiInfiniteForms K (fun n => linePiece K n) 1 ⊗[K] Character K}
    (hw : w ∈ semiInfiniteComplexCharge (linePiece K) 1 (Character K) c) :
    (annihilation K (fun n => linePiece K n) 1 0 y).rTensor (Character K) w ∈
      semiInfiniteComplexCharge (linePiece K) 1 (Character K) (c - 1) := by
  obtain ⟨t, rfl⟩ := hw
  refine ⟨(LinearMap.codRestrict _ (annihilation K (fun n => linePiece K n) 1 0 y ∘ₗ
    (charge K (fun n => linePiece K n) 1 c).subtype)
      fun u => annihilation_mem_charge_linePiece y u.2).rTensor (Character K) t, ?_⟩
  rw [← LinearMap.rTensor_comp_apply, LinearMap.subtype_comp_codRestrict,
    LinearMap.rTensor_comp_apply]

/-- For `spin = 0`, a cocycle `w` is `d (i(1) w)` (the contracting homotopy `i(1)`). -/
lemma d_annihilation_lineOne (C : SemiInfiniteComplex (linePiece K) 1 (Character K))
    (hC : C.spin = 0) {w : SemiInfiniteForms K (fun n => linePiece K n) 1 ⊗[K] Character K}
    (hw : C.d w = 0) :
    C.d ((annihilation K (fun n => linePiece K n) 1 0 lineOne).rTensor (Character K) w) = w := by
  have key := C.d_annihilation lineOne w
  rw [hw, map_zero, add_zero, hC, diagonal_line, lineOne_val, one_smul] at key
  exact key

/-- On the line `K` in degree `0`, cut at `1`, with coefficients in the nontrivial
character `K_χ`, every semi-infinite complex with the canonical structure `spin = 0` has
`H^{∞/2+c} = 0` in every charge `c`, which is `H^c(K, K_χ) = 0` (Frenkel–Gaitsgory §18.1: `g` in
one degree gives Lie algebra cohomology). Every charge-`c` cocycle `w` is `d (i(1) w)`. -/
theorem cohomology_line_character_spin_zero
    (C : SemiInfiniteComplex (linePiece K) 1 (Character K)) (hC : C.spin = 0) (c : ℤ) :
    Subsingleton (C.cohomology c) := by
  refine subsingleton_cohomology_of_cycles_le_boundaries C fun w hw => ?_
  obtain ⟨hdw, hwc⟩ := Submodule.mem_inf.1 hw
  rw [← d_annihilation_lineOne C hC (LinearMap.mem_ker.1 hdw)]
  exact Submodule.mem_map_of_mem (annihilation_rTensor_mem lineOne hwc)

/-- The semi-infinite structure is a parameter of the cohomology. For the line `K` in degree `0`,
cut at `1`, with coefficients in the nontrivial character `K_χ`: every complex with the canonical
structure `spin = 0` has `H^{∞/2+0} = 0`, which is `H⁰(K, K_χ) = 0` (Frenkel–Gaitsgory §18.1:
`g` in one degree gives Lie algebra cohomology); the structure `spin = -χ` shifted by a character
admits a complex (`d = 0`) with `H^{∞/2+0} ≠ 0`. -/
theorem cohomology_zero_line_character :
    (∀ C : SemiInfiniteComplex (linePiece K) 1 (Character K), C.spin = 0 →
      Subsingleton (C.cohomology 0)) ∧
    ∃ C : SemiInfiniteComplex (linePiece K) 1 (Character K),
      Nontrivial (C.cohomology 0) := by
  refine ⟨fun C hC => cohomology_line_character_spin_zero C hC 0, shiftedComplex, ?_⟩
  have : Nontrivial (SemiInfiniteForms K (fun n => linePiece K n) 1) := by
    unfold SemiInfiniteForms; infer_instance
  let one : Character K := (1 : K)
  let w : SemiInfiniteForms K (fun n => linePiece K n) 1 ⊗[K] Character K :=
    (1 : SemiInfiniteForms K (fun n => linePiece K n) 1) ⊗ₜ one
  have hcyc : w ∈ (shiftedComplex (K := K)).cycles 0 :=
    Submodule.mem_inf.2 ⟨LinearMap.mem_ker.2 rfl,
      ⟨⟨1, one_mem_charge_zero_linePiece⟩ ⊗ₜ one, rfl⟩⟩
  have hB : (shiftedComplex (K := K)).boundaries 0 = ⊥ :=
    eq_bot_iff.2 (by rintro _ ⟨v, _, rfl⟩; exact (Submodule.mem_bot K).2 rfl)
  have hw_ne : w ≠ 0 := by
    intro h
    let e : Character K →ₗ[K] K := (LinearEquiv.refl K K : Character K ≃ₗ[K] K).toLinearMap
    have h1 := congrArg ((TensorProduct.rid K _).toLinearMap ∘ₗ e.lTensor _) h
    simp only [map_zero] at h1
    change (TensorProduct.rid K (SemiInfiniteForms K (fun n => linePiece K n) 1))
      ((1 : SemiInfiniteForms K (fun n => linePiece K n) 1) ⊗ₜ[K] (1 : K)) = 0 at h1
    rw [TensorProduct.rid_tmul, one_smul] at h1
    exact one_ne_zero h1
  refine nontrivial_of_ne
    ⟨((shiftedComplex (K := K)).boundaries 0).mkQ w, Submodule.mem_map_of_mem hcyc⟩ 0 ?_
  intro h
  have h' : ((shiftedComplex (K := K)).boundaries 0).mkQ w = 0 := congrArg Subtype.val h
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hB] at h'
  exact hw_ne ((Submodule.mem_bot K).1 h')

end SemiInfiniteComplex.Sanity

namespace CFT.MoonshineSanity

namespace SemiInfiniteChecks

open SemiInfiniteForms.Sanity SemiInfiniteComplex.Sanity

variable {K : Type*} [Field K]

omit [Field K] in
/-- Adding a scalar `c • 1` to an endomorphism leaves its commutator with any other
endomorphism unchanged. -/
lemma commutator_add_smul_one {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (f a : Module.End R M) (c : R) :
    (f + c • 1) * a - a * (f + c • 1) = f * a - a * f := by
  rw [add_mul, mul_add, smul_one_mul, mul_smul_one]
  abel

/-- For the line in degree `0`, cut at `0`, there is no covector below the cut. -/
lemma range_inl_linePiece_zero :
    LinearMap.range ((ExteriorAlgebra.ι K :
        _ →ₗ[K] SemiInfiniteForms K (fun n => linePiece K n) 0) ∘ₗ
      LinearMap.inl K _ _) = ⊥ := by
  refine LinearMap.range_eq_bot.2 (LinearMap.ext fun f => ?_)
  have hf : f = 0 := DirectSum.ext fun i => LinearMap.ext fun v => by
    rw [linePiece_eq_zero (Int.ne_of_lt i.2) v, map_zero, map_zero]
  subst hf
  simp

/-- With nothing below the cut, `i*(φ)` for `φ` at or above the cut (a contraction that
restores a covector to the tail) raises the charge by one. -/
lemma creation_mem_charge_of_range_inl (g : ℤ → Type*) [∀ n, AddCommGroup (g n)]
    [∀ n, Module K (g n)] (s : ℤ)
    (hg : LinearMap.range ((ExteriorAlgebra.ι K : _ →ₗ[K] SemiInfiniteForms K g s) ∘ₗ
      LinearMap.inl K _ _) = ⊥) {n : ℤ} (hn : s ≤ n) (φ : Module.Dual K (g n)) {c : ℤ}
    {u : SemiInfiniteForms K g s} (hu : u ∈ charge K g s c) :
    creation K g s n φ u ∈ charge K g s (c + 1) := by
  have hle : charge K g s c ≤ (charge K g s (c + 1)).comap (creation K g s n φ) := by
    refine iSup_le fun a => iSup_le fun b => iSup_le fun h => ?_
    rw [hg]
    by_cases ha : a = 0
    · subst ha
      rw [pow_zero, one_mul]
      intro v hv
      rw [Submodule.mem_comap, creation, dif_neg (not_lt.mpr hn)]
      cases b with
      | zero =>
        rw [pow_zero] at hv
        obtain ⟨t, rfl⟩ := Submodule.mem_one.1 hv
        rw [CliffordAlgebra.contractLeft_algebraMap]
        exact zero_mem _
      | succ b =>
        refine Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem b
          (Submodule.mem_iSup_of_mem (by push_cast at h ⊢; omega) ?_))
        rw [pow_zero, one_mul]
        refine contractLeft_mem_pow _ ?_ _ b hv
        rintro _ ⟨x, rfl⟩
        exact ⟨_, rfl⟩
    · rw [Submodule.bot_pow ha, Submodule.bot_mul]
      exact bot_le
  exact Submodule.mem_comap.1 (hle hu)

/-- The differential `d = i*(φ₀) ⊗ 1` of the line in degree `0`, cut at `0`, with
coefficients in `K_χ`; on this side of the cut `i*(φ₀)` is the contraction with the coordinate. -/
abbrev tailLineD :
    Module.End K (SemiInfiniteForms K (fun n => linePiece K n) 0 ⊗[K] Character K) :=
  (creation K (fun n => linePiece K n) 0 0 coordinate).rTensor (Character K)

/-- Contracting twice with the coordinate gives zero. -/
lemma creation_tail_creation (u : SemiInfiniteForms K (fun n => linePiece K n) 0) :
    creation K (fun n => linePiece K n) 0 0 coordinate
      (creation K (fun n => linePiece K n) 0 0 coordinate u) = 0 := by
  rw [creation, dif_neg (lt_irrefl (0 : ℤ))]
  exact CliffordAlgebra.contractLeft_contractLeft (Q := 0) _ u

/-- On the line in degree `0`, cut at `0`, `i*(φ₀)` raises the charge by one. -/
lemma creation_coordinate_mem_charge {c : ℤ}
    {u : SemiInfiniteForms K (fun n => linePiece K n) 0}
    (hu : u ∈ charge K (fun n => linePiece K n) 0 c) :
    creation K (fun n => linePiece K n) 0 0 coordinate u ∈
      charge K (fun n => linePiece K n) 0 (c + 1) :=
  creation_mem_charge_of_range_inl (fun n => linePiece K n) 0 range_inl_linePiece_zero le_rfl
    coordinate hu

/-- The differential of the line cut at `0` squares to zero. -/
lemma tailLineD_tailLineD
    (w : SemiInfiniteForms K (fun n => linePiece K n) 0 ⊗[K] Character K) :
    tailLineD (tailLineD w) = 0 := by
  induction w using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | tmul u v =>
    rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, creation_tail_creation,
      TensorProduct.zero_tmul]
  | add w₁ w₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, add_zero]

/-- For `spin = 0` the diagonal action of the line on the forms cut at `0`, tensored with
`K_χ`, is `χ`. -/
lemma diagonal_tail_line (y : Line K)
    (w : SemiInfiniteForms K (fun n => linePiece K n) 0 ⊗[K] Character K) :
    semiInfiniteDiagonal (linePiece K) 0 (Character K) 0 y w = Line.val K y • w := by
  induction w using TensorProduct.induction_on with
  | zero => rw [map_zero, smul_zero]
  | tmul u v =>
    rw [semiInfiniteDiagonal_tmul, LinearMap.zero_apply, LinearMap.zero_apply,
      TensorProduct.zero_tmul, zero_add]
    exact TensorProduct.tmul_smul (Line.val K y) u v
  | add w₁ w₂ h₁ h₂ => rw [map_add, h₁, h₂, smul_add]

/-- The Clifford relation for the coordinate at the cut,
`i*(φ₀) i(y) + i(y) i*(φ₀) = y`. -/
lemma creation_annihilation_coordinate (y : linePiece K 0)
    (u : SemiInfiniteForms K (fun n => linePiece K n) 0) :
    creation K (fun n => linePiece K n) 0 0 coordinate
        (annihilation K (fun n => linePiece K n) 0 0 y u) +
      annihilation K (fun n => linePiece K n) 0 0 y
        (creation K (fun n => linePiece K n) 0 0 coordinate u) =
      Line.val K (y : Line K) • u := by
  have := LinearMap.congr_fun
    (annihilation_mul_creation_add (K := K) (fun n => linePiece K n) 0 0 y coordinate) u
  rw [LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply, LinearMap.smul_apply,
    Module.End.one_apply] at this
  rw [add_comm]
  exact this

/-- `[d, i(y)] = y` on the line cut at `0`, for `y` in degree `0`. -/
lemma tailLineD_annihilation_zero (y : linePiece K 0)
    (w : SemiInfiniteForms K (fun n => linePiece K n) 0 ⊗[K] Character K) :
    tailLineD ((annihilation K (fun n => linePiece K n) 0 0 y).rTensor (Character K) w) +
      (annihilation K (fun n => linePiece K n) 0 0 y).rTensor (Character K) (tailLineD w) =
        Line.val K (y : Line K) • w :=
  rTensor_anticomm _ _ _ (creation_annihilation_coordinate y) w

/-- `[d, i(y)] = y` on the line cut at `0`, for `y` in a degree other than `0`, where
`y = 0`. -/
lemma tailLineD_annihilation_ne_zero {n : ℤ} (hn : n ≠ 0) (y : linePiece K n)
    (w : SemiInfiniteForms K (fun n => linePiece K n) 0 ⊗[K] Character K) :
    tailLineD ((annihilation K (fun n => linePiece K n) 0 n y).rTensor (Character K) w) +
      (annihilation K (fun n => linePiece K n) 0 n y).rTensor (Character K) (tailLineD w) =
        Line.val K (y : Line K) • w := by
  have hy0 : y = 0 := linePiece_eq_zero hn y
  have hv : Line.val K (y : Line K) = 0 := by rw [hy0]; rfl
  rw [hv, zero_smul, hy0, annihilation_zero, LinearMap.rTensor_zero, LinearMap.zero_apply,
    LinearMap.zero_apply, add_zero]
  exact (tailLineD (K := K)).map_zero

/-- The law `[d, i(y)] = Lie(y)` for the line cut at `0` and `spin = 0`. -/
lemma tailLineD_annihilation {n : ℤ} (y : linePiece K n)
    (w : SemiInfiniteForms K (fun n => linePiece K n) 0 ⊗[K] Character K) :
    tailLineD ((annihilation K (fun n => linePiece K n) 0 n y).rTensor (Character K) w) +
      (annihilation K (fun n => linePiece K n) 0 n y).rTensor (Character K) (tailLineD w) =
        semiInfiniteDiagonal (linePiece K) 0 (Character K) 0 y w := by
  rw [diagonal_tail_line]
  by_cases hn : n = 0
  · subst hn
    exact tailLineD_annihilation_zero y w
  · exact tailLineD_annihilation_ne_zero hn y w

/-- The differential of the line cut at `0` raises the charge by one. -/
lemma tailLineD_charge (c : ℤ) :
    (semiInfiniteComplexCharge (linePiece K) 0 (Character K) c).map tailLineD ≤
      semiInfiniteComplexCharge (linePiece K) 0 (Character K) (c + 1) := by
  rintro _ ⟨w, ⟨t, rfl⟩, rfl⟩
  refine ⟨((LinearMap.codRestrict _ (creation K (fun n => linePiece K n) 0 0 coordinate ∘ₗ
    (charge K (fun n => linePiece K n) 0 c).subtype)
      fun u => creation_coordinate_mem_charge u.2)).rTensor (Character K) t, ?_⟩
  rw [← LinearMap.rTensor_comp_apply, LinearMap.subtype_comp_codRestrict,
    LinearMap.rTensor_comp_apply]

/-- The anomaly law for `spin = 0` on the line cut at `0` with coefficients in `K_χ`. -/
lemma diagonal_lie_tail_line (x y : Line K)
    (w : SemiInfiniteForms K (fun n => linePiece K n) 0 ⊗[K] Character K) :
    semiInfiniteDiagonal (linePiece K) 0 (Character K) 0 x
        (semiInfiniteDiagonal (linePiece K) 0 (Character K) 0 y w) -
      semiInfiniteDiagonal (linePiece K) 0 (Character K) 0 y
        (semiInfiniteDiagonal (linePiece K) 0 (Character K) 0 x w) =
        semiInfiniteDiagonal (linePiece K) 0 (Character K) 0 ⁅x, y⁆ w := by
  rw [diagonal_tail_line, diagonal_tail_line, diagonal_tail_line, diagonal_tail_line,
    diagonal_tail_line]
  exact smul_smul_sub_smul_smul _ _ w

/-- The law `[spin(x), i(y)] = i([x, y])` for `spin = 0` on the line cut at `0`. -/
lemma zero_annihilation_tail_line {m n : ℤ} (x : linePiece K m) (y : linePiece K n) :
    (0 : Line K →ₗ[K] Module.End K (SemiInfiniteForms K (fun n => linePiece K n) 0)) x *
        annihilation K (fun n => linePiece K n) 0 n y -
      annihilation K (fun n => linePiece K n) 0 n y *
        (0 : Line K →ₗ[K] Module.End K (SemiInfiniteForms K (fun n => linePiece K n) 0)) x =
      annihilation K (fun n => linePiece K n) 0 (m + n)
        (GradedLieAlgebra.adRestrict (linePiece K) x n y) := by
  rw [adRestrict_linePiece, annihilation_zero, LinearMap.zero_apply, zero_mul, mul_zero,
    sub_zero]

/-- The law `[spin(x), i*(φ)] = i*(x · φ)` for `spin = 0` on the line cut at `0`. -/
lemma zero_creation_tail_line {m n : ℤ} (x : linePiece K m)
    (φ : Module.Dual K (linePiece K (m + n))) :
    (0 : Line K →ₗ[K] Module.End K (SemiInfiniteForms K (fun n => linePiece K n) 0)) x *
        creation K (fun n => linePiece K n) 0 (m + n) φ -
      creation K (fun n => linePiece K n) 0 (m + n) φ *
        (0 : Line K →ₗ[K] Module.End K (SemiInfiniteForms K (fun n => linePiece K n) 0)) x =
      creation K (fun n => linePiece K n) 0 n
        (-(φ ∘ₗ GradedLieAlgebra.adRestrict (linePiece K) x n)) := by
  rw [neg_comp_adRestrict_linePiece, creation_zero, LinearMap.zero_apply, zero_mul, mul_zero,
    sub_zero]

/-- The complex of the line in degree `0`, cut at `0` (its only nonzero piece lies at the
cut, on the tail side), with coefficients in `K_χ`, for the canonical structure `spin = 0`:
`d = i*(φ₀) ⊗ 1`, the contraction with the coordinate. -/
def tailLineComplex : SemiInfiniteComplex (linePiece K) 0 (Character K) where
  spin := 0
  spin_annihilation := zero_annihilation_tail_line
  spin_creation := zero_creation_tail_line
  diagonal_lie := diagonal_lie_tail_line
  d := tailLineD
  d_d := tailLineD_tailLineD
  d_annihilation := tailLineD_annihilation
  d_charge := tailLineD_charge

/-- The differential of `tailLineComplex` is nonzero: it sends `e₀ ⊗ 1` (the vacuum with
`g₀^*` removed) to `1 ⊗ 1 ≠ 0`. -/
lemma tailLineComplex_d_ne_zero : (tailLineComplex (K := K)).d ≠ 0 := by
  intro h
  have : Nontrivial (SemiInfiniteForms K (fun n => linePiece K n) 0) := by
    unfold SemiInfiniteForms; infer_instance
  let one : Character K := (1 : K)
  let e : SemiInfiniteForms K (fun n => linePiece K n) 0 :=
    ExteriorAlgebra.ι K ((0 : ⨁ m : {n : ℤ // n < 0}, Module.Dual K (linePiece K m)),
      DirectSum.lof K {n : ℤ // 0 ≤ n} (fun m => linePiece K m) ⟨0, le_rfl⟩ lineOne)
  have he : creation K (fun n => linePiece K n) 0 0 coordinate e = 1 := by
    rw [creation, dif_neg (lt_irrefl (0 : ℤ)), CliffordAlgebra.contractLeft_ι,
      LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.snd_apply,
      DirectSum.component.lof_self]
    exact map_one _
  have h0 : tailLineD (e ⊗ₜ[K] one) = 0 := LinearMap.congr_fun h (e ⊗ₜ[K] one)
  rw [LinearMap.rTensor_tmul, he] at h0
  let f : Character K →ₗ[K] K := (LinearEquiv.refl K K : Character K ≃ₗ[K] K).toLinearMap
  have h1 := congrArg ((TensorProduct.rid K _).toLinearMap ∘ₗ f.lTensor _) h0
  simp only [map_zero] at h1
  change (TensorProduct.rid K (SemiInfiniteForms K (fun n => linePiece K n) 0))
    ((1 : SemiInfiniteForms K (fun n => linePiece K n) 0) ⊗ₜ[K] (1 : K)) = 0 at h1
  rw [TensorProduct.rid_tmul, one_smul] at h1
  exact one_ne_zero h1

/-- With nothing below the cut, `i(y)` for `y` at or above the cut (wedging a tail vector,
which removes its dual from the tail) lowers the charge by one. -/
lemma annihilation_mem_charge_of_range_inl (g : ℤ → Type*) [∀ n, AddCommGroup (g n)]
    [∀ n, Module K (g n)] (s : ℤ)
    (hg : LinearMap.range ((ExteriorAlgebra.ι K : _ →ₗ[K] SemiInfiniteForms K g s) ∘ₗ
      LinearMap.inl K _ _) = ⊥) {n : ℤ} (hn : s ≤ n) (y : g n) {c : ℤ}
    {u : SemiInfiniteForms K g s} (hu : u ∈ charge K g s c) :
    annihilation K g s n y u ∈ charge K g s (c - 1) := by
  have hle : charge K g s c ≤ (charge K g s (c - 1)).comap (annihilation K g s n y) := by
    refine iSup_le fun a => iSup_le fun b => iSup_le fun h => ?_
    rw [hg]
    by_cases ha : a = 0
    · subst ha
      rw [pow_zero, one_mul]
      intro v hv
      rw [Submodule.mem_comap, annihilation, dif_neg (not_lt.mpr hn)]
      refine Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem (b + 1)
        (Submodule.mem_iSup_of_mem (by push_cast at h ⊢; omega) ?_))
      rw [pow_zero, one_mul, pow_succ']
      exact Submodule.mul_mem_mul ⟨_, rfl⟩ hv
    · rw [Submodule.bot_pow ha, Submodule.bot_mul]
      exact bot_le
  exact Submodule.mem_comap.1 (hle hu)

/-- On the line in degree `0`, cut at `0`, `i(y)` lowers the charge by one. -/
lemma annihilation_mem_charge_tail (y : linePiece K 0) {c : ℤ}
    {u : SemiInfiniteForms K (fun n => linePiece K n) 0}
    (hu : u ∈ charge K (fun n => linePiece K n) 0 c) :
    annihilation K (fun n => linePiece K n) 0 0 y u ∈
      charge K (fun n => linePiece K n) 0 (c - 1) :=
  annihilation_mem_charge_of_range_inl (fun n => linePiece K n) 0 range_inl_linePiece_zero
    le_rfl y hu

/-- On the line in degree `0`, cut at `0`, `i(y)` lowers the charge by one, on the
complex `Λ^{∞/2} ⊗ K_χ`. -/
lemma annihilation_rTensor_mem_tail (y : linePiece K 0) {c : ℤ}
    {w : SemiInfiniteForms K (fun n => linePiece K n) 0 ⊗[K] Character K}
    (hw : w ∈ semiInfiniteComplexCharge (linePiece K) 0 (Character K) c) :
    (annihilation K (fun n => linePiece K n) 0 0 y).rTensor (Character K) w ∈
      semiInfiniteComplexCharge (linePiece K) 0 (Character K) (c - 1) := by
  obtain ⟨t, rfl⟩ := hw
  refine ⟨(LinearMap.codRestrict _ (annihilation K (fun n => linePiece K n) 0 0 y ∘ₗ
    (charge K (fun n => linePiece K n) 0 c).subtype)
      fun u => annihilation_mem_charge_tail y u.2).rTensor (Character K) t, ?_⟩
  rw [← LinearMap.rTensor_comp_apply, LinearMap.subtype_comp_codRestrict,
    LinearMap.rTensor_comp_apply]

/-- For `spin = 0` on the line cut at `0`, a cocycle `w` is `d (i(1) w)`. -/
lemma d_annihilation_lineOne_tail (C : SemiInfiniteComplex (linePiece K) 0 (Character K))
    (hC : C.spin = 0) {w : SemiInfiniteForms K (fun n => linePiece K n) 0 ⊗[K] Character K}
    (hw : C.d w = 0) :
    C.d ((annihilation K (fun n => linePiece K n) 0 0 lineOne).rTensor (Character K) w) = w := by
  have key := C.d_annihilation lineOne w
  rw [hw, map_zero, add_zero, hC, diagonal_tail_line, lineOne_val, one_smul] at key
  exact key

/-- The laws `spin_annihilation` and `spin_creation` of a semi-infinite complex see `spin` only
through its commutators with `i(y)` and `i*(φ)`, and these are unchanged when `spin` is shifted
to `spin' = spin + α(·) • 1` for ANY linear functional `α` on `g`, a character or not. With
`diagonal_lie_iff_spin_lie` this says that, for `V ≠ 0`, the structure admits a shifted spin
exactly when it is a representation of `g`; since `α` need not vanish on brackets, the shift can
absorb a cocycle `γ` with `α ⁅x, y⁆ = -γ(x, y)` (on a central extension, a value on the centre).
Catalogue: qt-def-semi-infinite-brst-cohomology. -/
theorem spin_add_scalar_commutators {L : Type*} [LieRing L] [LieAlgebra K L]
    {𝓖 : ℤ → Submodule K L} {s : ℤ}
    (spin spin' : L →ₗ[K] Module.End K (SemiInfiniteForms K (fun n => 𝓖 n) s))
    (α : L →ₗ[K] K) (h : spin' = spin + α.smulRight 1) :
    (∀ {m n : ℤ} (x : 𝓖 m) (y : 𝓖 n),
      spin' x * annihilation K (fun n => 𝓖 n) s n y -
          annihilation K (fun n => 𝓖 n) s n y * spin' x =
        spin x * annihilation K (fun n => 𝓖 n) s n y -
          annihilation K (fun n => 𝓖 n) s n y * spin x) ∧
    ∀ {m n : ℤ} (x : 𝓖 m) (φ : Module.Dual K (𝓖 (m + n))),
      spin' x * creation K (fun n => 𝓖 n) s (m + n) φ -
          creation K (fun n => 𝓖 n) s (m + n) φ * spin' x =
        spin x * creation K (fun n => 𝓖 n) s (m + n) φ -
          creation K (fun n => 𝓖 n) s (m + n) φ * spin x := by
  subst h
  refine ⟨fun x y => ?_, fun x φ => ?_⟩ <;>
    rw [LinearMap.add_apply, LinearMap.smulRight_apply, commutator_add_smul_one]

/-- The semi-infinite complex in the tail regime. For the line `K` in degree `0`, cut at `0`, the
only nonzero piece `g₀` lies at the cut, on the tail side, so `i(y)` wedges a tail vector and
`i*(φ)` contracts one (the branches of `annihilation` and `creation` at or above the cut). With
coefficients in the nontrivial character `K_χ` there is a complex with the canonical structure
`spin = 0` and a nonzero differential `d = i*(φ₀) ⊗ 1`, and every complex with `spin = 0` has
`H^{∞/2+c} = 0` in every charge `c`, which is `H^c(K, K_χ) = 0`: every charge-`c` cocycle `w` is
`d (i(1) w)`, and `i(1)` lowers the charge by one through the tail.
Catalogue: qt-def-semi-infinite-brst-cohomology. -/
theorem cohomology_tail_line_character :
    (∃ C : SemiInfiniteComplex (linePiece K) 0 (Character K), C.spin = 0 ∧ C.d ≠ 0) ∧
      ∀ C : SemiInfiniteComplex (linePiece K) 0 (Character K), C.spin = 0 →
        ∀ c : ℤ, Subsingleton (C.cohomology c) := by
  refine ⟨⟨tailLineComplex, rfl, tailLineComplex_d_ne_zero⟩, fun C hC c => ?_⟩
  refine subsingleton_cohomology_of_cycles_le_boundaries C fun w hw => ?_
  obtain ⟨hdw, hwc⟩ := Submodule.mem_inf.1 hw
  rw [← d_annihilation_lineOne_tail C hC (LinearMap.mem_ker.1 hdw)]
  exact Submodule.mem_map_of_mem (annihilation_rTensor_mem_tail lineOne hwc)

end SemiInfiniteChecks

end CFT.MoonshineSanity
