/-
The bar resolution of a module.
-/
import Canon.Lemmas.ChainFactorization.DerivedExtension.BarProduct

/-!
# The bar resolution of a module

The totalisation of the levels, the level counted in the degree, is a left module: a morphism of
degree `r` acts on level `n` with the sign `(-1) ^ (n r)` and the product of an element of degree
`m` in level `p` with one of level `q` carries the sign `(-1) ^ (q m)`.  Its augmentation is a
quasi-isomorphism to the module.

* `barResolution`: the module.
* `barAugment`, `quasiIso_barAugment`: the quasi-isomorphism to `M`.
-/

universe u

noncomputable section

namespace ChainFactorization.DerivedExtension

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory GComplex
open scoped TensorProduct DirectSum Classical

variable {R : Type u} [Field R] {A : Type u} [Category.{u} A] [Preadditive A] [Linear R A]
  [ChainDGCategory R A] [DGSymmetricMonoidalCategory R A]
  (M : LeftModule.{u, u, u, u} R A)

/-- The totalisation at one object, the level counted in the degree. -/
@[reducible]
def totalGrading (b : A) : GComplex.{u, u} R :=
  GComplex.sum fun n : ℕ =>
    GComplex.shift (GComplex.ofFamily (barLevel M (n + 1)).toComplexFamily b) n

/-- The elements of a total degree, in the plain direct sum. -/
def totalSumDeg (b : A) : ℤ → Submodule R (⨁ n, (barLevel M (n + 1)).obj b) :=
  (totalGrading M b).deg

/-- The elements of a total degree. -/
def totalDeg (b : A) : ℤ → Submodule R (levelSum M b).carrier := totalSumDeg M b

/-- The decomposition by total degree, in the plain direct sum. -/
@[instance_reducible]
def totalSumDecomposition (b : A) : DirectSum.Decomposition (totalSumDeg M b) :=
  (totalGrading M b).decomposition

theorem lof_mem_totalSum {b : A} {n : ℕ} {q : ℤ} {x : (barLevel M (n + 1)).obj b}
    (hx : x ∈ (barLevel M (n + 1)).deg b (q - n)) :
    DirectSum.lof R ℕ (fun m => (barLevel M (m + 1)).obj b) n x ∈ totalSumDeg M b q :=
  GComplex.lof_mem (fun n : ℕ =>
    GComplex.shift (GComplex.ofFamily (barLevel M (n + 1)).toComplexFamily b) n) hx

theorem totalSumDeg_le {b : A} {q : ℤ} {S : Submodule R (⨁ n, (barLevel M (n + 1)).obj b)}
    (h : ∀ (n : ℕ), ∀ x ∈ (barLevel M (n + 1)).deg b (q - n),
      DirectSum.lof R ℕ (fun m => (barLevel M (m + 1)).obj b) n x ∈ S) :
    totalSumDeg M b q ≤ S :=
  iSup_le fun n => Submodule.map_le_iff_le_comap.2 fun x hx => h n x hx

theorem levelIn_mem_total {b : A} {n : ℕ} {m q : ℤ} {x : (barLevel M (n + 1)).obj b}
    (hx : x ∈ (barLevel M (n + 1)).deg b m) (h : m + n = q) :
    levelIn M b n x ∈ totalDeg M b q :=
  lof_mem_totalSum M (by rwa [← h, add_sub_cancel_right])

/-- A submodule with the elements of total degree `q` in each level contains all of them. -/
theorem totalDeg_le {b : A} {q : ℤ} {S : Submodule R (levelSum M b).carrier}
    (h : ∀ (n : ℕ) (m : ℤ) (x : (barLevel M (n + 1)).obj b),
      x ∈ (barLevel M (n + 1)).deg b m → m + n = q → levelIn M b n x ∈ S) :
    totalDeg M b q ≤ S :=
  totalSumDeg_le M fun n x hx => h n (q - n) x hx (by ring)

/-- The component of a level of an element. -/
def levelPart (b : A) (n : ℕ) : (levelSum M b).carrier →ₗ[R] (barLevel M (n + 1)).obj b :=
  DirectSum.component R ℕ (fun m => (barLevel M (m + 1)).obj b) n

theorem levelPart_levelIn {b : A} (n : ℕ) (x : (barLevel M (n + 1)).obj b) :
    levelPart M b n (levelIn M b n x) = x :=
  DirectSum.component.lof_self R (M := fun m => (barLevel M (m + 1)).obj b) n x

theorem levelPart_mem {b : A} {n : ℕ} {p : ℤ} {t : (levelSum M b).carrier}
    (ht : t ∈ (levelSum M b).deg p) : levelPart M b n t ∈ (barLevel M (n + 1)).deg b p :=
  levelSum_deg_le M (S := ((barLevel M (n + 1)).deg b p).comap (levelPart M b n))
    (fun k x hx => by
      rw [Submodule.mem_comap]
      rcases eq_or_ne k n with rfl | hk
      · rwa [levelPart_levelIn]
      · have : levelPart M b n (levelIn M b k x) = 0 :=
          DirectSum.of_eq_of_ne (β := fun m => (barLevel M (m + 1)).obj b) k n x hk.symm
        rw [this]; exact zero_mem _) ht

/-- The product of homogeneous elements of two levels is homogeneous in one level. -/
theorem exists_levelProd_eq {p q : ℕ} {b b' : A} {m i : ℤ} {X : (barLevel M (p + 1)).obj b}
    {Y : (barLevel M (q + 1)).obj b'} (hX : X ∈ (barLevel M (p + 1)).deg b m)
    (hY : Y ∈ (barLevel M (q + 1)).deg b' i) :
    ∃ w ∈ (barLevel M (p + q + 1)).deg (tensorObj b b') (m + i),
      levelProd M b b' (levelIn M b p X) (levelIn M b' q Y) =
        levelIn M (tensorObj b b') (p + q) w := by
  obtain ⟨w, hw⟩ := levelProd_levelIn_mem_range M X Y
  refine ⟨w, ?_, hw.symm⟩
  rw [← levelPart_levelIn M (p + q) w, hw]
  exact levelPart_mem M (levelProd_mem M (levelIn_mem M hX) (levelIn_mem M hY))

/-- The total differential. -/
def totalDiff (b : A) : (levelSum M b).carrier →ₗ[R] (levelSum M b).carrier :=
  (barFaces M b).totalD

theorem totalDiff_levelIn {b : A} (n : ℕ) (x : (barLevel M (n + 1)).obj b) :
    totalDiff M b (levelIn M b n x) =
      FaceComplex.sign R n • levelIn M b n ((barLevel M (n + 1)).d b x) +
        levelBoundary M b (levelIn M b n x) := by
  refine ((barFaces M b).totalD_lof n x).trans (congrArg₂ (· + ·) rfl ?_)
  rcases n with _ | n
  · exact (levelBoundary_zero M x).symm
  · exact ((barFaces M b).boundary_succ n x).trans (levelBoundary_succ M n x).symm

/-- The action, with the sign of the level. -/
def totalAct (b b' : A) :
    (b ⟶ b') →ₗ[R] (levelSum M b).carrier →ₗ[R] (levelSum M b').carrier :=
  LinearMap.flip (levelDesc M (T := (b ⟶ b') →ₗ[R] (levelSum M b').carrier) fun n =>
    LinearMap.llcomp R (b ⟶ b') ((barLevel M (n + 1)).obj b') (levelSum M b').carrier
      (levelIn M b' n) ∘ₗ ((barLevel M (n + 1)).act ∘ₗ
        (GComplex.hom b b').scale fun r => koszul R (n * r)).flip)

theorem totalAct_levelIn {b b' : A} {r : ℤ} {ψ : b ⟶ b'} (hψ : ψ ∈ homDeg b b' r) (n : ℕ)
    (x : (barLevel M (n + 1)).obj b) :
    totalAct M b b' ψ (levelIn M b n x) =
      koszul R (n * r) • levelAct M b b' ψ (levelIn M b n x) := by
  rw [totalAct, LinearMap.flip_apply, levelDesc_levelIn, levelAct_levelIn, ← map_smul]
  show levelIn M b' n ((barLevel M (n + 1)).act ((GComplex.hom b b').scale _ ψ) x) = _
  rw [scale_apply (GComplex.hom b b') _ hψ, map_smul, LinearMap.smul_apply]

/-- On a boundary the sign is that of the level below. -/
theorem totalAct_levelBoundary {b b' : A} {r : ℤ} {ψ : b ⟶ b'} (hψ : ψ ∈ homDeg b b' r) (n : ℕ)
    (x : (barLevel M (n + 1)).obj b) :
    totalAct M b b' ψ (levelBoundary M b (levelIn M b n x)) =
      koszul R (n * r + r) • levelAct M b b' ψ (levelBoundary M b (levelIn M b n x)) := by
  rcases n with _ | n
  · simp [levelBoundary_zero]
  · rw [levelBoundary_succ, totalAct_levelIn M hψ]
    congr 1
    exact koszul_congr ⟨-r, by push_cast; ring⟩

/-- The product, with its sign. -/
def totalMul (b b' : A) : (levelSum M b).carrier →ₗ[R] (levelSum M b').carrier →ₗ[R]
    (levelSum M (tensorObj b b')).carrier :=
  levelDesc M (T := (levelSum M b').carrier →ₗ[R] (levelSum M (tensorObj b b')).carrier) fun p =>
    (levelDesc M (T := (barLevel M (p + 1)).obj b →ₗ[R] (levelSum M (tensorObj b b')).carrier)
      fun q => ((levelMul M p q).app b b' ∘ₗ
        (GComplex.ofFamily (barLevel M (p + 1)).toComplexFamily b).scale
          fun m => koszul R (q * m)).flip).flip

theorem totalMul_levelIn {b b' : A} {p : ℕ} {m : ℤ} {X : (barLevel M (p + 1)).obj b}
    (hX : X ∈ (barLevel M (p + 1)).deg b m) (q : ℕ) (Y : (barLevel M (q + 1)).obj b') :
    totalMul M b b' (levelIn M b p X) (levelIn M b' q Y) =
      koszul R (q * m) • levelProd M b b' (levelIn M b p X) (levelIn M b' q Y) := by
  rw [totalMul, levelDesc_levelIn, LinearMap.flip_apply, levelDesc_levelIn, LinearMap.flip_apply,
    LinearMap.comp_apply, scale_apply (GComplex.ofFamily (barLevel M (p + 1)).toComplexFamily b) _ hX,
    map_smul, LinearMap.smul_apply, levelProd_levelIn]

theorem totalMul_levelBoundary_left {b b' : A} {p : ℕ} {m : ℤ} {X : (barLevel M (p + 1)).obj b}
    (hX : X ∈ (barLevel M (p + 1)).deg b m) (q : ℕ) (Y : (barLevel M (q + 1)).obj b') :
    totalMul M b b' (levelBoundary M b (levelIn M b p X)) (levelIn M b' q Y) =
      koszul R (q * m) •
        levelProd M b b' (levelBoundary M b (levelIn M b p X)) (levelIn M b' q Y) := by
  rcases p with _ | p
  · simp [levelBoundary_zero]
  · rw [levelBoundary_succ, totalMul_levelIn M
      (sum_mem fun i _ => Submodule.smul_mem _ _ ((barFace M (p + 1) i).app_mem hX))]

theorem totalMul_levelBoundary_right {b b' : A} {p : ℕ} {m : ℤ} {X : (barLevel M (p + 1)).obj b}
    (hX : X ∈ (barLevel M (p + 1)).deg b m) (q : ℕ) (Y : (barLevel M (q + 1)).obj b') :
    totalMul M b b' (levelIn M b p X) (levelBoundary M b' (levelIn M b' q Y)) =
      koszul R (q * m + m) •
        levelProd M b b' (levelIn M b p X) (levelBoundary M b' (levelIn M b' q Y)) := by
  rcases q with _ | q
  · simp [levelBoundary_zero]
  · rw [levelBoundary_succ, totalMul_levelIn M hX]
    congr 1
    exact koszul_congr ⟨-m, by push_cast; ring⟩

theorem totalDiff_mem {b : A} {q : ℤ} {t : (levelSum M b).carrier} (ht : t ∈ totalDeg M b q) :
    totalDiff M b t ∈ totalDeg M b (q - 1) :=
  totalDeg_le M (S := (totalDeg M b (q - 1)).comap (totalDiff M b)) (fun n m x hx h => by
    rw [Submodule.mem_comap, totalDiff_levelIn]
    refine add_mem (Submodule.smul_mem _ _
      (levelIn_mem_total M ((barLevel M (n + 1)).d_mem hx) (by rw [← h]; ring))) ?_
    rcases n with _ | n
    · rw [levelBoundary_zero]; exact zero_mem _
    · rw [levelBoundary_succ]
      exact levelIn_mem_total M (sum_mem fun i _ => Submodule.smul_mem _ _
        ((barFace M (n + 1) i).app_mem hx)) (by rw [← h]; push_cast; ring)) ht

theorem totalAct_mem {b b' : A} {r q : ℤ} {ψ : b ⟶ b'} {t : (levelSum M b).carrier}
    (hψ : ψ ∈ homDeg b b' r) (ht : t ∈ totalDeg M b q) :
    totalAct M b b' ψ t ∈ totalDeg M b' (q + r) :=
  totalDeg_le M (S := (totalDeg M b' (q + r)).comap (totalAct M b b' ψ)) (fun n m x hx h => by
    rw [Submodule.mem_comap, totalAct_levelIn M hψ, levelAct_levelIn]
    exact Submodule.smul_mem _ _
      (levelIn_mem_total M ((barLevel M (n + 1)).act_mem hψ hx) (by rw [← h]; ring))) ht

theorem d_totalAct {b b' : A} {r : ℤ} {ψ : b ⟶ b'} (hψ : ψ ∈ homDeg b b' r)
    (t : (levelSum M b).carrier) :
    totalDiff M b' (totalAct M b b' ψ t) = totalAct M b b' (ChainDGCategory.d b b' ψ) t +
      koszul R r • totalAct M b b' ψ (totalDiff M b t) := by
  refine LinearMap.congr_fun (levelSum_ext M (F := totalDiff M b' ∘ₗ totalAct M b b' ψ)
    (G := totalAct M b b' (ChainDGCategory.d b b' ψ) +
      koszul R r • (totalAct M b b' ψ ∘ₗ totalDiff M b)) fun n x => ?_) t
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply]
  rw [totalAct_levelIn M hψ, totalAct_levelIn M (ChainDGCategory.d_mem hψ), map_smul,
    totalDiff_levelIn M n x, map_add, map_smul, totalAct_levelIn M hψ,
    totalAct_levelBoundary M hψ n x, levelAct_levelIn, totalDiff_levelIn,
    ← levelAct_levelIn M ψ n x, levelBoundary_act, levelAct_levelIn, levelAct_levelIn,
    (barLevel M (n + 1)).d_act x hψ, negOnePow_smul (R := R), map_add, map_smul, sign_eq_koszul]
  simp only [smul_add, smul_smul, ← koszul_add]
  rw [koszul_congr (R := R) (m := ↑n * r + ↑n) (n := ↑n * (r - 1)) ⟨↑n, by ring⟩,
    koszul_congr (R := R) (m := ↑n * r + (↑n + r)) (n := r + (↑n + ↑n * r)) ⟨0, by ring⟩,
    koszul_congr (R := R) (m := r + (↑n * r + r)) (n := ↑n * r) ⟨r, by ring⟩]
  abel

theorem totalAct_id {b : A} (t : (levelSum M b).carrier) : totalAct M b b (𝟙 b) t = t :=
  LinearMap.congr_fun (levelSum_ext M (F := totalAct M b b (𝟙 b)) (G := LinearMap.id)
    fun n x => by
      rw [totalAct_levelIn M (id_mem b), levelAct_id, mul_zero]
      simp [koszul]) t

theorem totalAct_comp {b b' b'' : A} (ψ : b ⟶ b') (ψ' : b' ⟶ b'') (t : (levelSum M b).carrier) :
    totalAct M b b'' (ψ ≫ ψ') t = totalAct M b' b'' ψ' (totalAct M b b' ψ t) := by
  refine LinearMap.congr_fun (levelSum_ext M (F := totalAct M b b'' (ψ ≫ ψ'))
    (G := totalAct M b' b'' ψ' ∘ₗ totalAct M b b' ψ) fun n x => ?_) t
  rw [LinearMap.comp_apply]
  refine (GComplex.hom b b').induction (P := fun ψ => totalAct M b b'' (ψ ≫ ψ') (levelIn M b n x) =
    totalAct M b' b'' ψ' (totalAct M b b' ψ (levelIn M b n x))) (by simp) (fun {r ψ} hψ => ?_)
    (fun s s' h h' => by simp only [Preadditive.add_comp, map_add, LinearMap.add_apply, h, h']) ψ
  refine (GComplex.hom b' b'').induction (P := fun ψ' =>
    totalAct M b b'' (ψ ≫ ψ') (levelIn M b n x) =
      totalAct M b' b'' ψ' (totalAct M b b' ψ (levelIn M b n x))) (by simp) (fun {r' ψ'} hψ' => ?_)
    (fun s s' h h' => by simp only [Preadditive.comp_add, map_add, LinearMap.add_apply, h, h']) ψ'
  rw [totalAct_levelIn M (comp_mem hψ hψ'), totalAct_levelIn M hψ, map_smul, levelAct_levelIn M ψ,
    totalAct_levelIn M hψ', levelAct_levelIn, levelAct_levelIn, (barLevel M (n + 1)).act_comp,
    smul_smul, ← koszul_add, mul_add]

theorem totalMul_mem {b b' : A} {m n : ℤ} {X : (levelSum M b).carrier}
    {Y : (levelSum M b').carrier} (hX : X ∈ totalDeg M b m) (hY : Y ∈ totalDeg M b' n) :
    totalMul M b b' X Y ∈ totalDeg M (tensorObj b b') (m + n) := by
  refine totalDeg_le M (S := Submodule.comap ((totalMul M b b').flip Y)
    (totalDeg M (tensorObj b b') (m + n))) (fun p i x hx hp => ?_) hX
  refine totalDeg_le M (S := Submodule.comap (totalMul M b b' (levelIn M b p x))
    (totalDeg M (tensorObj b b') (m + n))) (fun q j y hy hq => ?_) hY
  obtain ⟨w, hw, e⟩ := exists_levelProd_eq M hx hy
  rw [Submodule.mem_comap, totalMul_levelIn M hx, e]
  exact Submodule.smul_mem _ _ (levelIn_mem_total M hw (by rw [← hp, ← hq]; push_cast; ring))

theorem d_totalMul {b b' : A} {m : ℤ} {X : (levelSum M b).carrier} (Y : (levelSum M b').carrier)
    (hX : X ∈ totalDeg M b m) :
    totalDiff M _ (totalMul M b b' X Y) = totalMul M b b' (totalDiff M b X) Y +
      koszul R m • totalMul M b b' X (totalDiff M b' Y) := by
  refine totalDeg_le M (S := LinearMap.eqLocus (totalDiff M _ ∘ₗ (totalMul M b b').flip Y)
    ((totalMul M b b').flip Y ∘ₗ totalDiff M b +
      koszul R m • (totalMul M b b').flip (totalDiff M b' Y))) (fun p i x hx hp => ?_) hX
  refine LinearMap.congr_fun (levelSum_ext M
    (F := totalDiff M _ ∘ₗ totalMul M b b' (levelIn M b p x))
    (G := totalMul M b b' (totalDiff M b (levelIn M b p x)) +
      koszul R m • (totalMul M b b' (levelIn M b p x) ∘ₗ totalDiff M b'))
    fun q y => ?_) Y
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply]
  have e1 : totalDiff M _ (levelProd M b b' (levelIn M b p x) (levelIn M b' q y)) =
      koszul R (p + q) • (levelSum M _).d
        (levelProd M b b' (levelIn M b p x) (levelIn M b' q y)) +
      levelBoundary M _ (levelProd M b b' (levelIn M b p x) (levelIn M b' q y)) := by
    obtain ⟨w, hw⟩ := levelProd_levelIn_mem_range M x y
    rw [← hw, d_levelIn, totalDiff_levelIn, sign_eq_koszul, Nat.cast_add]
  rw [totalMul_levelIn M hx, map_smul, e1, d_levelProd M _ (levelIn_mem M hx),
    levelBoundary_levelProd, totalDiff_levelIn, totalDiff_levelIn, map_add, map_add, map_smul,
    map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    totalMul_levelIn M ((barLevel M (p + 1)).d_mem hx), totalMul_levelIn M hx,
    totalMul_levelBoundary_left M hx, totalMul_levelBoundary_right M hx, d_levelIn, d_levelIn]
  simp only [sign_eq_koszul, smul_add, smul_smul, ← koszul_add]
  subst hp
  rw [koszul_congr (R := R) (m := ↑q * i + (↑p + ↑q)) (n := ↑p + ↑q * (i - 1)) ⟨↑q, by ring⟩,
    koszul_congr (R := R) (m := ↑q * i + (↑p + ↑q + i)) (n := i + ↑p + (↑q + ↑q * i))
      ⟨0, by ring⟩,
    koszul_congr (R := R) (m := ↑q * i + ↑p) (n := i + ↑p + (↑q * i + i)) ⟨-i, by ring⟩]
  abel

theorem totalMul_act {b b' c c' : A} {m r : ℤ} (φ : b ⟶ c) {ψ : b' ⟶ c'}
    {X : (levelSum M b).carrier} (Y : (levelSum M b').carrier) (hX : X ∈ totalDeg M b m)
    (hψ : ψ ∈ homDeg b' c' r) :
    totalMul M c c' (totalAct M b c φ X) (totalAct M b' c' ψ Y) =
      koszul R (m * r) • totalAct M _ _ (tensorHom φ ψ) (totalMul M b b' X Y) := by
  refine (GComplex.hom b c).induction (P := fun φ =>
    totalMul M c c' (totalAct M b c φ X) (totalAct M b' c' ψ Y) =
      koszul R (m * r) • totalAct M _ _ (tensorHom φ ψ) (totalMul M b b' X Y)) (by simp)
    (fun {t φ} hφ => ?_)
    (fun s s' h h' => by simp only [map_add, LinearMap.add_apply, h, h', smul_add]) φ
  refine totalDeg_le M (S := LinearMap.eqLocus
    ((totalMul M c c').flip (totalAct M b' c' ψ Y) ∘ₗ totalAct M b c φ)
    (koszul R (m * r) • (totalAct M _ _ (tensorHom φ ψ) ∘ₗ (totalMul M b b').flip Y)))
    (fun p i x hx hp => ?_) hX
  refine LinearMap.congr_fun (levelSum_ext M
    (F := totalMul M c c' (totalAct M b c φ (levelIn M b p x)) ∘ₗ totalAct M b' c' ψ)
    (G := koszul R (m * r) •
      (totalAct M _ _ (tensorHom φ ψ) ∘ₗ totalMul M b b' (levelIn M b p x))) fun q y => ?_) Y
  simp only [LinearMap.comp_apply, LinearMap.smul_apply]
  have e1 : totalAct M _ _ (tensorHom φ ψ)
        (levelProd M b b' (levelIn M b p x) (levelIn M b' q y)) =
      koszul R ((p + q) * (t + r)) • levelAct M _ _ (tensorHom φ ψ)
        (levelProd M b b' (levelIn M b p x) (levelIn M b' q y)) := by
    obtain ⟨w, hw⟩ := levelProd_levelIn_mem_range M x y
    rw [← hw, totalAct_levelIn M (tensorHom_mem hφ hψ), Nat.cast_add]
  have e2 : levelProd M c c' (levelAct M b c φ (levelIn M b p x))
      (levelAct M b' c' ψ (levelIn M b' q y)) = koszul R (i * r) • levelAct M _ _ (tensorHom φ ψ)
        (levelProd M b b' (levelIn M b p x) (levelIn M b' q y)) :=
    levelProd_act M φ _ (levelIn_mem M hx) hψ
  rw [levelAct_levelIn, levelAct_levelIn] at e2
  rw [totalAct_levelIn M hφ, totalAct_levelIn M hψ, levelAct_levelIn, levelAct_levelIn,
    map_smul, map_smul, LinearMap.smul_apply,
    totalMul_levelIn M ((barLevel M (p + 1)).act_mem hφ hx), e2, totalMul_levelIn M hx, map_smul,
    e1]
  simp only [smul_smul, ← koszul_add]
  subst hp
  congr 1
  exact koszul_congr ⟨-(p * r), by ring⟩

theorem totalMul_assoc {b b' b'' : A} (X : (levelSum M b).carrier)
    (Y : (levelSum M b').carrier) (Z : (levelSum M b'').carrier) :
    totalAct M _ _ (associator b b' b'').hom
        (totalMul M _ b'' (totalMul M b b' X Y) Z) =
      totalMul M b _ X (totalMul M b' b'' Y Z) := by
  refine LinearMap.congr_fun (levelSum_ext M
    (F := totalAct M _ _ (associator b b' b'').hom ∘ₗ (totalMul M _ b'').flip Z ∘ₗ
      (totalMul M b b').flip Y)
    (G := (totalMul M b _).flip (totalMul M b' b'' Y Z)) fun p x => ?_) X
  refine LinearMap.congr_fun (levelSum_ext M
    (F := totalAct M _ _ (associator b b' b'').hom ∘ₗ (totalMul M _ b'').flip Z ∘ₗ
      totalMul M b b' (levelIn M b p x))
    (G := totalMul M b _ (levelIn M b p x) ∘ₗ (totalMul M b' b'').flip Z) fun q y => ?_) Y
  refine LinearMap.congr_fun (levelSum_ext M
    (F := totalAct M _ _ (associator b b' b'').hom ∘ₗ
      totalMul M _ b'' (totalMul M b b' (levelIn M b p x) (levelIn M b' q y)))
    (G := totalMul M b _ (levelIn M b p x) ∘ₗ totalMul M b' b'' (levelIn M b' q y))
    fun r z => ?_) Z
  simp only [LinearMap.comp_apply]
  refine (GComplex.ofFamily (barLevel M (p + 1)).toComplexFamily b).induction (P := fun x =>
    totalAct M _ _ (associator b b' b'').hom (totalMul M _ b''
        (totalMul M b b' (levelIn M b p x) (levelIn M b' q y)) (levelIn M b'' r z)) =
      totalMul M b _ (levelIn M b p x) (totalMul M b' b'' (levelIn M b' q y) (levelIn M b'' r z)))
    (by simp) (fun {m x} hx => ?_)
    (fun s s' h h' => by simp only [map_add, LinearMap.add_apply, h, h']) x
  refine (GComplex.ofFamily (barLevel M (q + 1)).toComplexFamily b').induction (P := fun y =>
    totalAct M _ _ (associator b b' b'').hom (totalMul M _ b''
        (totalMul M b b' (levelIn M b p x) (levelIn M b' q y)) (levelIn M b'' r z)) =
      totalMul M b _ (levelIn M b p x) (totalMul M b' b'' (levelIn M b' q y) (levelIn M b'' r z)))
    (by simp) (fun {i y} hy => ?_)
    (fun s s' h h' => by simp only [map_add, LinearMap.add_apply, h, h']) y
  obtain ⟨w, hw, e⟩ := exists_levelProd_eq M hx hy
  obtain ⟨v, hv⟩ := levelProd_levelIn_mem_range M y z
  have e1 : totalAct M _ _ (associator b b' b'').hom
        (levelProd M _ b'' (levelIn M _ (p + q) w) (levelIn M b'' r z)) =
      levelAct M _ _ (associator b b' b'').hom
        (levelProd M _ b'' (levelIn M _ (p + q) w) (levelIn M b'' r z)) := by
    obtain ⟨w', hw'⟩ := levelProd_levelIn_mem_range M w z
    rw [← hw', totalAct_levelIn M (associator_mem b b' b'').1, mul_zero]
    simp [koszul]
  rw [totalMul_levelIn M hx, map_smul, LinearMap.smul_apply, e, totalMul_levelIn M hw,
    totalMul_levelIn M hy, ← hv]
  simp only [map_smul]
  rw [totalMul_levelIn M hx, e1, hv, ← e, levelProd_assoc, smul_smul, smul_smul, ← koszul_add,
    ← koszul_add]
  congr 1
  exact koszul_congr ⟨0, by push_cast; ring⟩

theorem totalMul_braiding {b b' : A} {m n : ℤ} {X : (levelSum M b).carrier}
    {Y : (levelSum M b').carrier} (hX : X ∈ totalDeg M b m) (hY : Y ∈ totalDeg M b' n) :
    totalAct M _ _ (braiding b b').hom (totalMul M b b' X Y) =
      koszul R (m * n) • totalMul M b' b Y X := by
  refine totalDeg_le M (S := LinearMap.eqLocus
    (totalAct M _ _ (braiding b b').hom ∘ₗ (totalMul M b b').flip Y)
    (koszul R (m * n) • totalMul M b' b Y)) (fun p i x hx hp => ?_) hX
  refine totalDeg_le M (S := LinearMap.eqLocus
    (totalAct M _ _ (braiding b b').hom ∘ₗ totalMul M b b' (levelIn M b p x))
    (koszul R (m * n) • (totalMul M b' b).flip (levelIn M b p x))) (fun q j y hy hq => ?_) hY
  show totalAct M _ _ (braiding b b').hom (totalMul M b b' (levelIn M b p x) (levelIn M b' q y)) =
    koszul R (m * n) • totalMul M b' b (levelIn M b' q y) (levelIn M b p x)
  obtain ⟨w, hw⟩ := levelProd_levelIn_mem_range M x y
  rw [totalMul_levelIn M hx, totalMul_levelIn M hy, map_smul, ← hw,
    totalAct_levelIn M (braiding_mem b b').1, hw, levelProd_braiding M p q hx hy, mul_zero,
    show koszul R 0 = 1 by simp [koszul], one_smul, sign_eq_koszul, smul_smul, smul_smul,
    ← koszul_add, ← koszul_add, ← koszul_add]
  subst hp hq
  congr 1
  exact koszul_congr ⟨-(p * j), by push_cast; ring⟩

/-- **The bar resolution.** -/
def barResolution : LeftModule.{u, u, u, u} R A where
  obj b := (levelSum M b).carrier
  deg := totalDeg M
  decomposition b := totalSumDecomposition M b
  d := totalDiff M
  d_mem h := totalDiff_mem M h
  d_d {b} t := (barFaces M b).totalD_totalD t
  act {b b'} := totalAct M b b'
  act_mem hψ ht := totalAct_mem M hψ ht
  d_act t hψ := by
    rw [d_totalAct M hψ, negOnePow_smul (R := R)]
  act_id t := totalAct_id M t
  act_comp ψ ψ' t := totalAct_comp M ψ ψ' t
  μ b b' := TensorProduct.lift (totalMul M b b')
  μ_mem hX hY := by
    rw [TensorProduct.lift.tmul]
    exact totalMul_mem M hX hY
  d_μ Y hX := by
    simp only [TensorProduct.lift.tmul, negOnePow_smul (R := R)]
    exact d_totalMul M Y hX
  μ_act {_ _ _ _ _ _} φ {_ _} Y hX hψ := by
    simp only [TensorProduct.lift.tmul, negOnePow_smul (R := R)]
    exact totalMul_act M φ Y hX hψ
  μ_assoc X Y Z := by
    simp only [TensorProduct.lift.tmul]
    exact totalMul_assoc M X Y Z
  μ_braiding hX hY := by
    simp only [TensorProduct.lift.tmul, negOnePow_smul (R := R)]
    exact totalMul_braiding M hX hY

theorem augment_eq_levelAugment (b : A) :
    (barFaces M b).augment ((barFace M 0 0).app b) = levelAugment M b :=
  levelSum_ext M fun n x => by
    rcases n with _ | n
    · exact ((barFaces M b).augment_lof_zero _ x).trans (levelAugment_zero M x).symm
    · exact ((barFaces M b).augment_lof_succ ((barFace M 0 0).app b) n x).trans
        (levelAugment_succ M n x).symm

/-- **The augmentation is a quasi-isomorphism.** -/
theorem isHomologyIso_levelAugment (b : A) :
    IsHomologyIso (totalDiff M b) (M.d b) (levelAugment M b) := by
  rw [← augment_eq_levelAugment]
  refine (barFaces M b).isHomologyIso_augment _ (M.d b) (fun x => (barFace M 0 0).d_app x)
    (fun x => (barFace_barFace M 0 (i := 0) (j := 0) le_rfl b x).symm) (levelUnit M 0 b)
    (fun y => barFace_zero_levelUnit M 0 y) (fun y => (d_levelUnit M (n := 0) y).symm)
    (fun n => levelUnit M (n + 1) b) (fun n x => (d_levelUnit M (n := n + 1) x).symm)
    (fun n x => barFace_zero_levelUnit M (n + 1) x) (fun x => barFace_succ_levelUnit M 0 0 x)
    fun n i x => barFace_succ_levelUnit M (n + 1) i x

/-- The augmentation, as a morphism of modules. -/
def barAugment : barResolution M ⟶ M where
  app := levelAugment M
  app_mem {b q t} ht :=
    totalDeg_le M (S := (M.deg b q).comap (levelAugment M b)) (fun n m x hx h => by
      rw [Submodule.mem_comap]
      rcases n with _ | n
      · rw [levelAugment_zero, ← h, Nat.cast_zero, add_zero]
        exact (barFace M 0 0).app_mem hx
      · rw [levelAugment_succ]
        exact zero_mem _) ht
  d_app {b} t := LinearMap.congr_fun (isHomologyIso_levelAugment M b).1 t
  app_act {b b'} ψ t := by
    refine LinearMap.congr_fun (levelSum_ext M (F := levelAugment M b' ∘ₗ totalAct M b b' ψ)
      (G := M.act ψ ∘ₗ levelAugment M b) fun n x => ?_) t
    simp only [LinearMap.comp_apply]
    refine (GComplex.hom b b').induction (P := fun ψ =>
      levelAugment M b' (totalAct M b b' ψ (levelIn M b n x)) =
        M.act ψ (levelAugment M b (levelIn M b n x))) (by simp) (fun {r ψ} hψ => ?_)
      (fun s s' h h' => by simp only [map_add, LinearMap.add_apply, h, h']) ψ
    rw [totalAct_levelIn M hψ, map_smul, levelAugment_act]
    rcases n with _ | n
    · simp [koszul]
    · simp [levelAugment_succ]
  app_μ {b b'} X Y := by
    suffices ∀ (X : (levelSum M b).carrier) (Y : (levelSum M b').carrier),
        levelAugment M _ (totalMul M b b' X Y) =
          M.μ b b' (levelAugment M b X ⊗ₜ levelAugment M b' Y) from this X Y
    intro X Y
    refine LinearMap.congr_fun (levelSum_ext M
      (F := levelAugment M _ ∘ₗ (totalMul M b b').flip Y)
      (G := M.μ b b' ∘ₗ (TensorProduct.mk R _ _).flip (levelAugment M b' Y) ∘ₗ levelAugment M b)
      fun p x => ?_) X
    refine LinearMap.congr_fun (levelSum_ext M
      (F := levelAugment M _ ∘ₗ totalMul M b b' (levelIn M b p x))
      (G := M.μ b b' ∘ₗ TensorProduct.mk R _ _ (levelAugment M b (levelIn M b p x)) ∘ₗ
        levelAugment M b') fun q y => ?_) Y
    simp only [LinearMap.comp_apply, TensorProduct.mk_apply]
    refine (GComplex.ofFamily (barLevel M (p + 1)).toComplexFamily b).induction (P := fun x =>
      levelAugment M _ (totalMul M b b' (levelIn M b p x) (levelIn M b' q y)) =
        M.μ b b' (levelAugment M b (levelIn M b p x) ⊗ₜ levelAugment M b' (levelIn M b' q y)))
      (by simp) (fun {m x} hx => ?_)
      (fun s s' h h' => by
        simp only [map_add, LinearMap.add_apply, TensorProduct.add_tmul, h, h']) x
    rw [totalMul_levelIn M hx, map_smul, levelAugment_levelProd]
    rcases q with _ | q
    · simp [koszul]
    · simp [levelAugment_succ]

theorem quasiIso_barAugment : quasiIso (barAugment M) :=
  isHomologyIso_levelAugment M

end ChainFactorization.DerivedExtension
