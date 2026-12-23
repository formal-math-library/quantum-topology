import Canon.AlgebraicTopology.Spectrum.Equivariant.Wirthmuller
import Mathlib.Analysis.InnerProductSpace.PiL2

open CategoryTheory OnePoint Filter Topology
open scoped Matrix

local notation "O(" n ")" => Matrix.orthogonalGroup (Fin n) ℝ

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Spectrum.Equivariant.Wirthmuller

section SphereSpectrum

/-- A map `P × X⁺ → Z⁺`, `∞` on `P × {∞}`, is continuous if it is continuous on `P × X` and
proper in `X` locally uniformly in `P`. -/
theorem continuous_elim_infty {P X Z : Type*} [TopologicalSpace P] [TopologicalSpace X]
    [TopologicalSpace Z] [T2Space X] (g : P → X → OnePoint Z)
    (hg : Continuous fun q : P × X => g q.1 q.2)
    (hp : ∀ p₀ (t : Set Z), IsClosed t → IsCompact t → ∃ U ∈ 𝓝 p₀, ∃ L : Set X, IsCompact L ∧
      ∀ p ∈ U, ∀ x, g p x ∈ ((↑) '' t : Set (OnePoint Z)) → x ∈ L) :
    Continuous fun q : P × OnePoint X => q.2.elim ∞ (g q.1) := by
  refine continuous_iff_continuousAt.2 fun ⟨p₀, x₀⟩ => ?_
  induction x₀ using OnePoint.rec with
  | infty =>
    refine (hasBasis_nhds_infty.tendsto_right_iff).2 fun t ⟨htc, htk⟩ => ?_
    obtain ⟨U, hU, L, hL, hUL⟩ := hp p₀ t htc htk
    have hN : ((↑) '' Lᶜ ∪ {∞} : Set (OnePoint X)) ∈ 𝓝 ∞ :=
      hasBasis_nhds_infty.mem_of_mem ⟨hL.isClosed, hL⟩
    filter_upwards [prod_mem_nhds hU hN] with ⟨p, x⟩ ⟨hp', hx⟩
    induction x using OnePoint.rec with
    | infty => exact Or.inr rfl
    | coe x =>
      rw [← compl_image_coe]
      intro hxt
      obtain ⟨y, hy, hyx⟩ := hx.resolve_right (by simp)
      rw [coe_injective hyx] at hy
      exact hy (hUL p hp' x hxt)
  | coe x₀ =>
    have he : IsOpenEmbedding (Prod.map id (↑) : P × X → P × OnePoint X) :=
      IsOpenEmbedding.id.prodMap isOpenEmbedding_coe
    exact (he.continuousAt_iff (x := (p₀, x₀))).1 hg.continuousAt

/-- `‖a‖ ≤ n ‖A a‖` for `A ∈ O(n)`. -/
theorem norm_le_of_orthogonal {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ Matrix.orthogonalGroup (Fin n) ℝ) (a : Fin n → ℝ) :
    ‖a‖ ≤ n * ‖A *ᵥ a‖ := by
  have h1 : Aᵀ * A = 1 := by
    have := (Matrix.mem_unitaryGroup_iff').1 hA
    simpa [Matrix.star_eq_conjTranspose] using this
  have ha : a = Aᵀ *ᵥ (A *ᵥ a) := by rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  have hi : a i = ∑ j, Aᵀ i j * (A *ᵥ a) j := congrFun ha i
  rw [hi]
  calc ‖∑ j, Aᵀ i j * (A *ᵥ a) j‖ ≤ ∑ j, ‖Aᵀ i j * (A *ᵥ a) j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin n, ‖A *ᵥ a‖ := Finset.sum_le_sum fun j _ => by
        rw [norm_mul]
        have := entry_norm_bound_of_unitary hA j i
        exact (mul_le_of_le_one_left (norm_nonneg _) this).trans (norm_le_pi_norm _ j)
    _ = n * ‖A *ᵥ a‖ := by simp

/-- Concatenation `Sⁿ × Sᵐ → Sᵏ`, `∞` if either argument is `∞`. -/
def sphereσ (n m k : ℕ) (h : n + m = k) (x : OnePoint (Fin n → ℝ))
    (v : OnePoint (Fin m → ℝ)) : OnePoint (Fin k → ℝ) :=
  v.elim ∞ fun b => x.elim ∞ fun a => ((Fin.append a b ∘ Fin.cast h.symm : Fin k → ℝ) : _)

/-- Both halves of a concatenation are no longer than it. -/
theorem norm_append_le {n m k : ℕ} (h : n + m = k) (a : Fin n → ℝ) (b : Fin m → ℝ) :
    ‖a‖ ≤ ‖(Fin.append a b ∘ Fin.cast h.symm : Fin k → ℝ)‖ ∧
      ‖b‖ ≤ ‖(Fin.append a b ∘ Fin.cast h.symm : Fin k → ℝ)‖ := by
  subst h
  constructor <;> refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  · simpa using norm_le_pi_norm (Fin.append a b) (Fin.castAdd m i)
  · simpa using norm_le_pi_norm (Fin.append a b) (Fin.natAdd n i)

/-- Compact sets of `ℝᵏ` are bounded. -/
theorem exists_ball_of_compact {k : ℕ} {t : Set (Fin k → ℝ)} (ht : IsCompact t) :
    ∃ r, ∀ w ∈ t, ‖w‖ ≤ r := by
  obtain ⟨r, hr⟩ := ht.isBounded.subset_closedBall 0
  exact ⟨r, fun w hw => by simpa using hr hw⟩

/-- Concatenation `Sⁿ × Sᵐ → Sᵏ` is continuous. -/
theorem continuous_sphereσ (n m k : ℕ) (h : n + m = k) :
    Continuous fun p : OnePoint (Fin n → ℝ) × OnePoint (Fin m → ℝ) => sphereσ n m k h p.1 p.2 := by
  have hcat : Continuous fun q : (Fin m → ℝ) × (Fin n → ℝ) =>
      (Fin.append q.2 q.1 ∘ Fin.cast h.symm : Fin k → ℝ) := by
    subst h
    refine continuous_pi fun i => ?_
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Function.comp_apply, Fin.cast_eq_self, Fin.append_left]; fun_prop
    · simp only [Function.comp_apply, Fin.cast_eq_self, Fin.append_right]; fun_prop
  have hin : Continuous fun q : (Fin m → ℝ) × OnePoint (Fin n → ℝ) =>
      q.2.elim ∞ fun a =>
        ((Fin.append a q.1 ∘ Fin.cast h.symm : Fin k → ℝ) : OnePoint (Fin k → ℝ)) := by
    refine continuous_elim_infty (fun b a => ((Fin.append a b ∘ Fin.cast h.symm : Fin k → ℝ) :
      OnePoint (Fin k → ℝ))) (continuous_coe.comp hcat) fun b₀ t _ ht => ?_
    obtain ⟨r, hr⟩ := exists_ball_of_compact ht
    refine ⟨_, univ_mem, Metric.closedBall 0 r, isCompact_closedBall _ _, fun b _ a hat => ?_⟩
    obtain ⟨w, hw, hwe⟩ := hat
    rw [coe_injective.eq_iff] at hwe
    simpa [hwe] using (norm_append_le h a b).1.trans (hr _ (hwe ▸ hw))
  refine (continuous_elim_infty (fun (x : OnePoint (Fin n → ℝ)) (b : Fin m → ℝ) => x.elim ∞ fun a =>
    ((Fin.append a b ∘ Fin.cast h.symm : Fin k → ℝ) : OnePoint (Fin k → ℝ)))
    (hin.comp continuous_swap) fun x₀ t _ ht => ?_)
  obtain ⟨r, hr⟩ := exists_ball_of_compact ht
  refine ⟨_, univ_mem, Metric.closedBall 0 r, isCompact_closedBall _ _, fun x _ b hbt => ?_⟩
  induction x using OnePoint.rec with
  | infty => simp at hbt
  | coe a =>
    obtain ⟨w, hw, hwe⟩ := hbt
    rw [elim_some, coe_injective.eq_iff] at hwe
    simpa [hwe] using (norm_append_le h a b).2.trans (hr _ (hwe ▸ hw))

/-- The block sum `A ⊕ B` acts on `Fin.append a b` coordinatewise. -/
theorem blockSum_mulVec {n m k : ℕ} (h : n + m = k)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin m) (Fin m) ℝ) (a : Fin n → ℝ)
    (b : Fin m → ℝ) :
    Matrix.reindex (finSumFinEquiv.trans (finCongr h)) (finSumFinEquiv.trans (finCongr h))
      (Matrix.fromBlocks A 0 0 B) *ᵥ (Fin.append a b ∘ Fin.cast h.symm) =
      Fin.append (A *ᵥ a) (B *ᵥ b) ∘ Fin.cast h.symm := by
  have hs : ∀ {p q : ℕ} (x : Fin p → ℝ) (y : Fin q → ℝ),
      Sum.elim x y ∘ finSumFinEquiv.symm = Fin.append x y := fun x y => by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      simp only [Function.comp_apply, finSumFinEquiv_symm_apply_castAdd,
        finSumFinEquiv_symm_apply_natAdd, Sum.elim_inl, Sum.elim_inr, Fin.append_left,
        Fin.append_right]
  subst h
  rw [Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv, Equiv.symm_symm, ← hs, ← hs]
  funext i
  simp only [Matrix.fromBlocks_mulVec, Function.comp_def, Equiv.trans_apply,
    Equiv.symm_trans_apply, finCongr_symm, finCongr_apply, Fin.cast_eq_self,
    Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, Matrix.zero_mulVec, add_zero, zero_add]

/-- The sphere spectrum `Sₙ = (ℝⁿ)⁺`, `O(n)` acting by matrices, structure maps concatenation. -/
def sphereSpectrum : OrthogonalSpectrum.{0} where
  X n := OnePoint (Fin n → ℝ)
  base _ := ∞
  act n A := OnePoint.map (A : Matrix (Fin n) (Fin n) ℝ).mulVec
  σ := sphereσ
  act_one n x := by induction x using OnePoint.rec <;> simp
  act_mul n A B x := by induction x using OnePoint.rec <;> simp [Matrix.mulVec_mulVec]
  act_base _ _ := rfl
  continuous_act n := by
    have : (fun p : O(n) × OnePoint (Fin n → ℝ) =>
        OnePoint.map (p.1 : Matrix (Fin n) (Fin n) ℝ).mulVec p.2) =
        fun p => p.2.elim ∞ fun a => (((p.1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ a : Fin n → ℝ) :
          OnePoint (Fin n → ℝ)) := by
      funext ⟨A, x⟩; induction x using OnePoint.rec <;> rfl
    rw [this]
    refine continuous_elim_infty (fun (A : O(n)) (a : Fin n → ℝ) =>
      (((A : Matrix (Fin n) (Fin n) ℝ) *ᵥ a : Fin n → ℝ) : OnePoint (Fin n → ℝ)))
      (continuous_coe.comp ((continuous_subtype_val.comp continuous_fst).matrix_mulVec
        continuous_snd)) fun A₀ t _ ht => ?_
    obtain ⟨r, hr⟩ := exists_ball_of_compact ht
    refine ⟨_, univ_mem, Metric.closedBall 0 (n * r), isCompact_closedBall _ _,
      fun A _ a hat => ?_⟩
    obtain ⟨w, hw, hwe⟩ := hat
    rw [coe_injective.eq_iff] at hwe
    have := norm_le_of_orthogonal A.2 a
    simp only [Metric.mem_closedBall, dist_zero_right]
    exact this.trans (mul_le_mul_of_nonneg_left (hwe ▸ hr _ hw) (by positivity))
  continuous_σ n m k h := continuous_sphereσ n m k h
  σ_base n m k h v := by induction v using OnePoint.rec <;> rfl
  σ_infty _ _ _ _ _ := rfl
  σ_zero n x := by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe a =>
      simp only [sphereσ, elim_some]
      congr 1
      rw [Fin.append_right_nil _ _ rfl]
      rfl
  σ_assoc n m p k l h₁ h₂ x a b := by
    subst h₁ h₂
    induction x using OnePoint.rec with
    | infty => rfl
    | coe c =>
      simp only [sphereσ, elim_some]
      congr 1
      show Fin.append (Fin.append c a) b ∘ Fin.cast _ = _
      rw [Fin.append_assoc, Function.comp_assoc]
      rfl
  σ_equivariant n m k h A B C hC x v := by
    induction v using OnePoint.rec with
    | infty => rfl
    | coe b =>
      induction x using OnePoint.rec with
      | infty => rfl
      | coe a =>
        simp only [sphereσ, map_some, elim_some]
        rw [hC, blockSum_mulVec]

end SphereSpectrum

section Induction

/-- `O(n)` is closed in the matrices, hence locally compact. -/
instance (n : ℕ) : LocallyCompactSpace O(n) := by
  have : LocallyCompactSpace (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → ℝ))
  have hc : IsClosed {A : Matrix (Fin n) (Fin n) ℝ | star A * A = 1 ∧ A * star A = 1} :=
    (isClosed_eq (continuous_id.matrix_conjTranspose.matrix_mul continuous_id)
      continuous_const).inter
      (isClosed_eq (continuous_id.matrix_mul continuous_id.matrix_conjTranspose) continuous_const)
  have he : (O(n) : Set (Matrix (Fin n) (Fin n) ℝ)) =
      {A | star A * A = 1 ∧ A * star A = 1} := Set.ext fun A => Unitary.mem_iff
  rw [← he] at hc
  exact hc.isClosedEmbedding_subtypeVal.locallyCompactSpace

variable {G : Type} [Group G] [TopologicalSpace G] {H : Subgroup G}
  (Y : OrthogonalGSpectrum.{0} H)

/-- Level `n` of `G ⋉_H Y`: the balanced product `G ⋉_H Yₙ`. -/
abbrev IndLevel (n : ℕ) : Type := H.BalancedProduct (Y.obj.V.X n) (Y.obj.V.base n)

variable {Y}

/-- The class `[g, y]`. -/
def indMk {n : ℕ} (g : G) (y : Y.obj.V.X n) : IndLevel Y n := Quot.mk _ (g, y)

/-- The basepoint: `[g, ∗] = [g', ∗]`. -/
theorem indMk_base (n : ℕ) (g g' : G) :
    indMk (Y := Y) g (Y.obj.V.base n) = indMk g' (Y.obj.V.base n) :=
  Quot.sound (Or.inl ⟨rfl, rfl⟩)

/-- `[gh, a] = [g, ha]`. -/
theorem indMk_mul {n : ℕ} (g : G) (h : H) (a : Y.obj.V.X n) :
    indMk (Y := Y) (g * h) a = indMk g ((Y.obj.ρ h).f n a) :=
  Quot.sound (Or.inr ⟨g, h, a, rfl, rfl⟩)

/-- `G × Yₙ → G ⋉_H Yₙ` is a quotient map. -/
theorem isQuotientMap_indMk (n : ℕ) :
    Topology.IsQuotientMap fun p : G × Y.obj.V.X n => indMk (Y := Y) p.1 p.2 :=
  isQuotientMap_quot_mk

/-- Descend a map out of `G × Yₙ`. -/
def indLift {n : ℕ} {Z : Sort*} (F : G → Y.obj.V.X n → Z)
    (hb : ∀ g g', F g (Y.obj.V.base n) = F g' (Y.obj.V.base n))
    (hm : ∀ g (h : H) a, F (g * h) a = F g ((Y.obj.ρ h).f n a)) : IndLevel Y n → Z :=
  Quot.lift (fun p => F p.1 p.2) (by
    rintro ⟨g, y⟩ ⟨g', y'⟩ (⟨h1, h2⟩ | ⟨k, h, a, e1, e2⟩)
    · simp only at h1 h2; subst h1 h2; exact hb g g'
    · simp only [Prod.mk.injEq] at e1 e2
      obtain ⟨rfl, rfl⟩ := e1; obtain ⟨rfl, rfl⟩ := e2; exact hm _ _ _)

/-- `indLift` on a class. -/
@[simp] theorem indLift_mk {n : ℕ} {Z : Sort*} (F : G → Y.obj.V.X n → Z) (hb hm) (g : G) (y) :
    indLift F hb hm (indMk g y) = F g y := rfl

/-- Every point of `G ⋉_H Yₙ` is a class `[g, y]`. -/
theorem indLevel_ind {n : ℕ} {P : IndLevel Y n → Prop} (h : ∀ g y, P (indMk g y)) (x) : P x :=
  Quot.ind (fun p => h p.1 p.2) x

variable (Y)

/-- The induced orthogonal spectrum `G ⋉_H Y`, level `n` the balanced product `G ⋉_H Yₙ`. -/
def indSpectrum : OrthogonalSpectrum.{0} where
  X n := IndLevel Y n
  base n := indMk 1 (Y.obj.V.base n)
  act n A := indLift (fun g y => indMk g (Y.obj.V.act n A y))
    (fun g g' => by simp only [Y.obj.V.act_base]; exact indMk_base n g g')
    (fun g h a => by rw [indMk_mul, (Y.obj.ρ h).f_act])
  σ n m k hk := indLift (fun g y v => indMk g (Y.obj.V.σ n m k hk y v))
    (fun g g' => funext fun v => by simp only [Y.obj.V.σ_base]; exact indMk_base k g g')
    (fun g h a => funext fun v => by rw [indMk_mul, (Y.obj.ρ h).f_σ])
  act_one n := indLevel_ind fun g y => by simp only [indLift_mk, Y.obj.V.act_one]
  act_mul n A B := indLevel_ind fun g y => by simp only [indLift_mk, Y.obj.V.act_mul]
  act_base n A := by simp only [indLift_mk, Y.obj.V.act_base]
  continuous_act n := (isQuotientMap_indMk n).continuous_lift_prod_right
    ((isQuotientMap_indMk n).continuous.comp (continuous_fst.comp continuous_snd |>.prodMk
      ((Y.obj.V.continuous_act n).comp (continuous_fst.prodMk
        (continuous_snd.comp continuous_snd)))))
  continuous_σ n m k hk := (isQuotientMap_indMk n).continuous_lift_prod_left
    ((isQuotientMap_indMk k).continuous.comp ((continuous_fst.comp continuous_fst).prodMk
      ((Y.obj.V.continuous_σ n m k hk).comp ((continuous_snd.comp continuous_fst).prodMk
        continuous_snd))))
  σ_base n m k hk v := by simp only [indLift_mk, Y.obj.V.σ_base]
  σ_infty n m k hk := indLevel_ind fun g y => by
    simp only [indLift_mk, Y.obj.V.σ_infty]; exact indMk_base k g 1
  σ_zero n := indLevel_ind fun g y => by simp only [indLift_mk, Y.obj.V.σ_zero]
  σ_assoc n m p k l h₁ h₂ := indLevel_ind fun g y a b => by
    simp only [indLift_mk, Y.obj.V.σ_assoc]
  σ_equivariant n m k hk A B C hC := indLevel_ind fun g y v => by
    simp only [indLift_mk, Y.obj.V.σ_equivariant n m k hk A B C hC]

/-- Morphisms of orthogonal spectra agree when they agree levelwise. -/
theorem specHom_ext {X X' : OrthogonalSpectrum.{0}} {F F' : X ⟶ X'}
    (h : ∀ n x, F.f n x = F'.f n x) : F = F' := by
  obtain ⟨f, _, _, _, _⟩ := F
  obtain ⟨f', _, _, _, _⟩ := F'
  obtain rfl : f = f' := funext fun n => funext fun x => h n x
  rfl

variable [IsTopologicalGroup G]

/-- Left translation `[g', y] ↦ [g g', y]` on `G ⋉_H Y`. -/
def indTranslate (g : G) : indSpectrum Y ⟶ indSpectrum Y where
  f n := indLift (fun g' y => indMk (g * g') y) (fun _ _ => indMk_base n _ _)
    (fun g' h a => by rw [← mul_assoc, indMk_mul])
  continuous_f n := (isQuotientMap_indMk n).continuous_iff.2
    ((isQuotientMap_indMk n).continuous.comp
      ((continuous_const.mul continuous_fst).prodMk continuous_snd))
  f_base n := indMk_base n _ _
  f_act n A := indLevel_ind fun _ _ => rfl
  f_σ n m k hk := indLevel_ind fun _ _ _ => rfl

/-- The `G`-action on `G ⋉_H Y` by left translation. -/
def indRho : G →* End (indSpectrum Y) where
  toFun := indTranslate Y
  map_one' := specHom_ext fun n => indLevel_ind fun g y => by
    simp only [indTranslate, one_mul]; rfl
  map_mul' g g' := specHom_ext fun n => indLevel_ind fun g'' y => by
    simp only [indTranslate, mul_assoc]; rfl

variable [LocallyCompactSpace G]

/-- The induced orthogonal `G`-spectrum `G ⋉_H Y`. -/
def induce : OrthogonalGSpectrum.{0} G :=
  ⟨⟨indSpectrum Y, indRho Y⟩, fun n => (isQuotientMap_indMk n).continuous_lift_prod_right
    ((isQuotientMap_indMk n).continuous.comp ((continuous_fst.mul
      (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd)))⟩

/-- `G ⋉_H Y` as an `Induced`: each level is the balanced product itself. -/
def induced : OrthogonalGSpectrum.Induced H Y where
  spectrum := induce Y
  level n := Homeomorph.refl _
  level_smul n g x g' y hx := by
    change (indTranslate Y g).f n x = _
    rw [show x = indMk g' y from hx]; rfl
  level_act n B x g y hx := by
    change (indSpectrum Y).act n B x = _
    rw [show x = indMk g y from hx]; rfl
  level_σ n m k h x v g y hx := by
    change (indSpectrum Y).σ n m k h x v = _
    rw [show x = indMk g y from hx]; rfl

end Induction

/-- The subgroup `C₂ × 1 = ker(pr₂)` of `C₂ × C₂ = ℤˣ × ℤˣ`. -/
abbrev leftFactor : Subgroup (ℤˣ × ℤˣ) := (MonoidHom.snd ℤˣ ℤˣ).ker

/-- The sphere spectrum with trivial `C₂ × 1`-action. -/
abbrev sphereLeft : OrthogonalGSpectrum.{0} leftFactor :=
  (OrthogonalSpectrum.trivialAction leftFactor).obj sphereSpectrum

/-- The induced spectrum `(C₂ × C₂) ⋉_{C₂ × 1} S = Σ^∞_+ (C₂ × C₂)/(C₂ × 1)` of the sphere spectrum
with trivial action (Schwede, Construction 3.2.4; for `Y = S`, `G ⋉_H S = Σ^∞_+ G/H`). -/
def inducedSphere : OrthogonalGSpectrum.Induced leftFactor sphereLeft := induced sphereLeft

section TwistedSmash

/-- The block sum `A ⊕ B` of orthogonal matrices is orthogonal. -/
theorem blk_mem {n w : ℕ} (A : O(n)) (B : O(w)) :
    Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A.1 0 0 B.1) ∈ O(n + w) := by
  have hA := (Matrix.mem_unitaryGroup_iff).1 A.2
  have hB := (Matrix.mem_unitaryGroup_iff).1 B.2
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at hA hB
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_reindex,
    Matrix.fromBlocks_conjTranspose, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
  simp [hA, hB, Matrix.fromBlocks_one]

/-- The block sum `A ⊕ B ∈ O(n + w)`. -/
def blk {n w : ℕ} (A : O(n)) (B : O(w)) : O(n + w) := ⟨_, blk_mem A B⟩

theorem blk_val {n w : ℕ} (A : O(n)) (B : O(w)) : (blk A B : Matrix (Fin (n + w)) (Fin (n + w)) ℝ) =
    Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A.1 0 0 B.1) := rfl

/-- Block sums multiply blockwise. -/
theorem blk_mul {n w : ℕ} (A A' : O(n)) (B B' : O(w)) :
    blk A B * blk A' B' = blk (A * A') (B * B') :=
  Subtype.ext <| by
    change Matrix.reindex _ _ _ * Matrix.reindex _ _ _ = Matrix.reindex _ _ _
    rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply,
      Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
    simp

/-- A block matrix on a vector of `ℝⁿ⁺ʷ`. -/
theorem fromBlocks_mulVec' {n w : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin w) (Fin w) ℝ)
    (u : Fin (n + w) → ℝ) :
    Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 B) *ᵥ u =
      Fin.append (A *ᵥ fun i => u (Fin.castAdd w i)) (B *ᵥ fun j => u (Fin.natAdd n j)) := by
  have := blockSum_mulVec (rfl : n + w = n + w) A B (fun i => u (Fin.castAdd w i))
    (fun j => u (Fin.natAdd n j))
  simp only [finCongr_refl, Equiv.trans_refl, Fin.append_castAdd_natAdd] at this
  simpa [Function.comp_def] using this

/-- `Fin.append` by values. -/
theorem append_apply {p q : ℕ} (u : Fin p → ℝ) (v : Fin q → ℝ) (i : Fin (p + q)) :
    Fin.append u v i = if h : (i : ℕ) < p then u ⟨i, h⟩ else v ⟨i - p, by omega⟩ := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [Fin.append_left, j.2]
  · simp [Fin.append_right]

/-- `finAddFlip` by values. -/
theorem finAddFlip_val {m n : ℕ} (i : Fin (m + n)) :
    (finAddFlip i : ℕ) = if (i : ℕ) < m then i + n else i - m := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [finAddFlip_apply_castAdd, j.2]; omega
  · simp [finAddFlip_apply_natAdd]

variable {n m k w : ℕ}

/-- The coordinate shuffle `ℝⁿ ⊕ ℝᵐ ⊕ ℝʷ ≅ ℝⁿ ⊕ ℝʷ ⊕ ℝᵐ` (`n + m = k`), by indices. -/
def shuffleEquiv (h : n + m = k) : Fin (k + w) ≃ Fin ((n + w) + m) where
  toFun i := ⟨if (i : ℕ) < n then i else if (i : ℕ) < k then i + w else i - m, by
    have := i.2; split_ifs <;> omega⟩
  invFun j := ⟨if (j : ℕ) < n then j else if (j : ℕ) < n + w then j + m else j - w, by
    have := j.2; split_ifs <;> omega⟩
  left_inv i := by ext; simp only; split_ifs <;> omega
  right_inv j := by ext; simp only; split_ifs <;> omega

theorem shuffleEquiv_val (h : n + m = k) (i : Fin (k + w)) : (shuffleEquiv (w := w) h i : ℕ) =
    if (i : ℕ) < n then (i : ℕ) else if (i : ℕ) < k then (i : ℕ) + w else (i : ℕ) - m := rfl

/-- `(x ⊕ z, b) ↦ x ⊕ b ⊕ z`: the opposite structure map of `sh^W S` on coordinates. -/
def shuffle (h : n + m = k) (c : Fin (n + w) → ℝ) (b : Fin m → ℝ) : Fin (k + w) → ℝ :=
  Fin.append c b ∘ shuffleEquiv h

/-- The shuffle as a homeomorphism `ℝ^{(n+w)+m} ≅ ℝ^{k+w}`. -/
def shuffleHomeo (h : n + m = k) : (Fin ((n + w) + m) → ℝ) ≃ₜ (Fin (k + w) → ℝ) :=
  (LinearEquiv.funCongrLeft ℝ ℝ (shuffleEquiv h)).toContinuousLinearEquiv.toHomeomorph

/-- The opposite structure map `S^{n+w} ∧ Sᵐ → S^{k+w}` of `sh^W S`. -/
def shσ (h : n + m = k) (y : OnePoint (Fin (n + w) → ℝ)) (v : OnePoint (Fin m → ℝ)) :
    OnePoint (Fin (k + w) → ℝ) :=
  (shuffleHomeo h).onePointCongr (sphereσ (n + w) m ((n + w) + m) rfl y v)

theorem shσ_coe (h : n + m = k) (c : Fin (n + w) → ℝ) (b : Fin m → ℝ) :
    shσ h (c : OnePoint _) (b : OnePoint _) =
      (↑(shuffle h c b) : OnePoint (Fin (k + w) → ℝ)) :=
  rfl

theorem shσ_infty_left (h : n + m = k) (v : OnePoint (Fin m → ℝ)) :
    shσ (w := w) h ∞ v = ∞ := by
  induction v using OnePoint.rec <;> rfl

theorem shσ_infty_right (h : n + m = k) (y : OnePoint (Fin (n + w) → ℝ)) :
    shσ h y ∞ = ∞ := rfl

theorem continuous_shσ (h : n + m = k) :
    Continuous fun p : OnePoint (Fin (n + w) → ℝ) × OnePoint (Fin m → ℝ) => shσ h p.1 p.2 :=
  (shuffleHomeo h).onePointCongr.continuous.comp (continuous_sphereσ _ _ _ rfl)

/-- The shuffle in block form: `shuffle (x ⊕ z) b = (x ⊕ b) ⊕ z`. -/
theorem shuffle_eq (h : n + m = k) (c : Fin (n + w) → ℝ) (b : Fin m → ℝ) :
    shuffle h c b = Fin.append (Fin.append (fun i => c (Fin.castAdd w i)) b ∘ Fin.cast h.symm)
      (fun j => c (Fin.natAdd n j)) := by
  funext i
  simp only [shuffle, Function.comp_apply, append_apply, shuffleEquiv_val, Fin.val_cast,
    Fin.val_castAdd, Fin.val_natAdd]
  repeat' split
  all_goals first | omega | (congr 1 <;> ext <;> (try simp) <;> omega)

/-- `shuffle (x, ()) = x`. -/
theorem shuffle_zero (c : Fin (n + w) → ℝ) (b : Fin 0 → ℝ) : shuffle (rfl : n + 0 = n) c b = c := by
  funext i
  simp only [shuffle, Function.comp_apply, append_apply, shuffleEquiv_val]
  repeat' split
  all_goals first | omega | (congr 1 <;> ext <;> (try simp) <;> omega)

/-- `shuffle (shuffle c a) b = shuffle c (a, b)`. -/
theorem shuffle_assoc {p l : ℕ} (h₁ : n + m = k) (h₂ : k + p = l) (h₃ : n + (m + p) = l)
    (c : Fin (n + w) → ℝ) (a : Fin m → ℝ) (b : Fin p → ℝ) :
    shuffle h₂ (shuffle h₁ c a) b = shuffle h₃ c (Fin.append a b) := by
  funext i
  simp only [shuffle, Function.comp_apply, append_apply, shuffleEquiv_val]
  repeat' split
  all_goals first | omega | (congr 1 <;> ext <;> (try simp) <;> omega)

theorem sph_act_mul {j : ℕ} (A' B' : O(j)) (x : OnePoint (Fin j → ℝ)) :
    sphereSpectrum.act j A' (sphereSpectrum.act j B' x) = sphereSpectrum.act j (A' * B') x :=
  (sphereSpectrum.act_mul j A' B' x).symm

theorem sph_act_one {j : ℕ} (x : OnePoint (Fin j → ℝ)) : sphereSpectrum.act j (1 : O(j)) x = x :=
  sphereSpectrum.act_one j x

theorem blk_one {n w : ℕ} : blk (1 : O(n)) (1 : O(w)) = 1 :=
  Subtype.ext (by simp [blk_val, Matrix.fromBlocks_one])

/-- Block sums pass through the shuffle. -/
theorem shuffle_blk (h : n + m = k) (A' : O(n)) (B' : O(w)) (C' : O(m)) (E : O(k))
    (hE : (E : Matrix (Fin k) (Fin k) ℝ) = Matrix.reindex (finSumFinEquiv.trans (finCongr h))
      (finSumFinEquiv.trans (finCongr h)) (Matrix.fromBlocks A'.1 0 0 C'.1))
    (c : Fin (n + w) → ℝ) (b : Fin m → ℝ) :
    shuffle h ((blk A' B' : Matrix (Fin (n + w)) (Fin (n + w)) ℝ) *ᵥ c)
        ((C' : Matrix (Fin m) (Fin m) ℝ) *ᵥ b) =
      (blk E B' : Matrix (Fin (k + w)) (Fin (k + w)) ℝ) *ᵥ shuffle h c b := by
  rw [shuffle_eq, shuffle_eq, blk_val, blk_val, fromBlocks_mulVec', fromBlocks_mulVec']
  simp only [Fin.append_left, Fin.append_right]
  congr 1
  rw [hE, blockSum_mulVec]

/-- The opposite structure map of `sh^W S` commutes with `1 ⊕ W`. -/
theorem shσ_blk_one (h : n + m = k) (B' : O(w)) (y : OnePoint (Fin (n + w) → ℝ))
    (v : OnePoint (Fin m → ℝ)) :
    shσ h (sphereSpectrum.act (n + w) (blk 1 B') y) v =
      sphereSpectrum.act (k + w) (blk 1 B') (shσ h y v) := by
  induction v using OnePoint.rec with
  | infty => rfl
  | coe b =>
    induction y using OnePoint.rec with
    | infty => rw [shσ_infty_left]; rfl
    | coe c =>
      have := shuffle_blk h 1 B' 1 1 (by subst h; simp [Matrix.fromBlocks_one]) c b
      rw [OneMemClass.coe_one, Matrix.one_mulVec] at this
      exact congrArg OnePoint.some this

/-- `σ(A y, B v) = (A ⊕ B)(σ(y, v))` for `sh^W S`. -/
theorem shσ_equivariant (h : n + m = k) (A' : O(n)) (C' : O(m)) (E : O(k))
    (hE : (E : Matrix (Fin k) (Fin k) ℝ) = Matrix.reindex (finSumFinEquiv.trans (finCongr h))
      (finSumFinEquiv.trans (finCongr h)) (Matrix.fromBlocks A'.1 0 0 C'.1))
    (y : OnePoint (Fin (n + w) → ℝ)) (v : OnePoint (Fin m → ℝ)) :
    shσ h (sphereSpectrum.act (n + w) (blk A' 1) y)
        (OnePoint.map (C' : Matrix (Fin m) (Fin m) ℝ).mulVec v) =
      sphereSpectrum.act (k + w) (blk E 1) (shσ h y v) := by
  induction v using OnePoint.rec with
  | infty => rfl
  | coe b =>
    induction y using OnePoint.rec with
    | infty => rw [shσ_infty_left]; rfl
    | coe c =>
      exact congrArg OnePoint.some (shuffle_blk h A' 1 C' E hE c b)

/-- `(blockSwap ⊕ 1) ∘ σ^{sh} = blockSwap ∘ σ`: the structure maps of `sh^W S` and `S` agree. -/
theorem shσ_structureMap (h : n + m = k) (h₁ : m + n = k) (h₂ : m + (n + w) = k + w)
    (h₃ : n + w + m = k + w) (y : OnePoint (Fin (n + w) → ℝ)) (v : OnePoint (Fin m → ℝ)) :
    sphereSpectrum.act (k + w) (blk (OrthogonalSpectrum.blockSwap m n k h₁) 1) (shσ h y v) =
      sphereSpectrum.act (k + w) (OrthogonalSpectrum.blockSwap m (n + w) (k + w) h₂)
        (sphereσ (n + w) m (k + w) h₃ y v) := by
  induction v using OnePoint.rec with
  | infty => rfl
  | coe b =>
    induction y using OnePoint.rec with
    | infty => rw [shσ_infty_left]; rfl
    | coe c =>
      refine congrArg OnePoint.some ?_
      change ((blk (OrthogonalSpectrum.blockSwap m n k h₁) 1 : O(k + w)) :
          Matrix (Fin (k + w)) (Fin (k + w)) ℝ) *ᵥ shuffle h c b =
        Equiv.Perm.permMatrix ℝ _ *ᵥ (Fin.append c b ∘ Fin.cast h₃.symm)
      rw [blk_val, fromBlocks_mulVec', OneMemClass.coe_one, Matrix.one_mulVec]
      change Fin.append (Equiv.Perm.permMatrix ℝ _ *ᵥ _) _ = _
      rw [PEquiv.toMatrix_toPEquiv_mulVec, PEquiv.toMatrix_toPEquiv_mulVec]
      funext i
      simp only [shuffle, Function.comp_apply, append_apply, shuffleEquiv_val, Equiv.trans_apply,
        finCongr_apply, Equiv.symm_trans_apply, finCongr_symm, Fin.val_cast, finAddFlip_val,
        Fin.val_castAdd, Fin.val_natAdd]
      repeat' split
      all_goals first | omega | (congr 1 <;> ext <;> (try simp) <;> omega)

end TwistedSmash

section TwistedSmashSpectrum

variable (G K : Type) [Group G] [TopologicalSpace G] [Group K] [TopologicalSpace K] {w : ℕ}
  (ρW : K →* O(w)) (A : Type) [TopologicalSpace A] [MulAction (G × K) A] (a₀ : A)

/-- The sphere spectrum with trivial `K`-action. -/
abbrev sphereK : OrthogonalGSpectrum.{0} K :=
  (OrthogonalSpectrum.trivialAction K).obj sphereSpectrum

/-- The relation of `A ∧_K S^{n+w}` on `A × S^{n+w}` (the one of `TwistedSmash.proj_eq_iff`). -/
def tsRel (n : ℕ) (p q : A × (sphereK K).obj.V.X (n + w)) : Prop :=
  ((p.1 = a₀ ∨ p.2 = (sphereK K).obj.V.base _) ∧ (q.1 = a₀ ∨ q.2 = (sphereK K).obj.V.base _)) ∨
    ∃ (k : K) (D : O(n + w)), (D : Matrix (Fin (n + w)) (Fin (n + w)) ℝ) = Matrix.reindex
      finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 0 0
        (ρW k).1) ∧ q = (((1 : G), k) • p.1,
          (sphereK K).obj.V.act _ D (((sphereK K).obj.ρ k).f _ p.2))

/-- Level `n` of `A ▷_{K,W} S = A ∧_K S^{n+w}`. -/
abbrev TsLevel (n : ℕ) : Type := Quot (tsRel G K ρW A a₀ n)

variable {G K ρW A a₀}

/-- A relation step is `(a, y) ↦ ((1, k) a, (1 ⊕ ρW k) y)` or inside the wedge. -/
theorem tsRel_cases {n : ℕ} {p q : A × OnePoint (Fin (n + w) → ℝ)}
    (r : tsRel G K ρW A a₀ n p q) :
    ((p.1 = a₀ ∨ p.2 = ∞) ∧ (q.1 = a₀ ∨ q.2 = ∞)) ∨
      ∃ k : K, q = (((1 : G), k) • p.1, sphereSpectrum.act (n + w) (blk 1 (ρW k)) p.2) := by
  rcases r with hw | ⟨k, D, hD, e⟩
  · exact Or.inl hw
  · obtain rfl : D = blk 1 (ρW k) := Subtype.ext hD
    exact Or.inr ⟨k, e⟩

theorem tsRel_of {n : ℕ} (a : A) (y : OnePoint (Fin (n + w) → ℝ)) (k : K) :
    tsRel G K ρW A a₀ n (a, y) (((1 : G), k) • a, sphereSpectrum.act (n + w) (blk 1 (ρW k)) y) :=
  Or.inr ⟨k, blk 1 (ρW k), rfl, rfl⟩

theorem tsRel_wedge {n : ℕ} (p q : A × OnePoint (Fin (n + w) → ℝ)) (hp : p.1 = a₀ ∨ p.2 = ∞)
    (hq : q.1 = a₀ ∨ q.2 = ∞) : tsRel G K ρW A a₀ n p q :=
  Or.inl ⟨hp, hq⟩

variable (G K ρW A a₀)

/-- The orthogonal spectrum `A ∧_K sh^W S`: level `n` is `A ∧_K S^{n+w}`, `O(n)` acting by
`B ⊕ 1`, structure maps `(x ⊕ z) ∧ b ↦ x ⊕ b ⊕ z`. -/
def tsSpectrum : OrthogonalSpectrum.{0} where
  X n := TsLevel G K ρW A a₀ n
  base n := Quot.mk _ (a₀, ∞)
  act n B := Quot.lift (fun p => Quot.mk _ (p.1, sphereSpectrum.act (n + w) (blk B 1) p.2)) (by
    rintro ⟨a, y⟩ ⟨a', y'⟩ r
    rcases tsRel_cases r with ⟨hp, hq⟩ | ⟨k, e⟩
    · refine Quot.sound (tsRel_wedge _ _ (hp.imp id fun e => ?_) (hq.imp id fun e => ?_)) <;>
        (simp only at e ⊢; rw [e]; rfl)
    · simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      refine (Quot.sound (tsRel_of a _ k)).trans ?_
      congr 2
      exact (sph_act_mul _ _ y).trans ((congrArg (sphereSpectrum.act (n + w) · y)
        (by rw [blk_mul, blk_mul]; simp only [mul_one, one_mul])).trans (sph_act_mul _ _ y).symm))
  σ n m k h := Quot.lift (fun p v => Quot.mk _ (p.1, shσ (w := w) h p.2 v)) (by
    rintro ⟨a, y⟩ ⟨a', y'⟩ r
    funext v
    rcases tsRel_cases r with ⟨hp, hq⟩ | ⟨k', e⟩
    · refine Quot.sound (tsRel_wedge _ _ (hp.imp id fun e => ?_) (hq.imp id fun e => ?_)) <;>
        (simp only at e ⊢; rw [e, shσ_infty_left])
    · simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      refine (Quot.sound (tsRel_of a _ k')).trans ?_
      congr 2
      exact (shσ_blk_one h (ρW k') y v).symm)
  act_one n := Quot.ind fun p => congrArg (Quot.mk _) (Prod.ext rfl
    ((congrArg (sphereSpectrum.act (n + w) · p.2) blk_one).trans (sph_act_one p.2)))
  act_mul n B B' := Quot.ind fun p => congrArg (Quot.mk _) (Prod.ext rfl
    ((congrArg (sphereSpectrum.act (n + w) · p.2) (by rw [blk_mul, mul_one])).trans
      (sph_act_mul _ _ p.2).symm))
  act_base n B := rfl
  continuous_act n := isQuotientMap_quot_mk.continuous_lift_prod_right
    (continuous_quot_mk.comp ((continuous_fst.comp continuous_snd).prodMk
      ((sphereSpectrum.continuous_act (n + w)).comp
        ((Continuous.subtype_mk ((continuous_subtype_val.matrix_fromBlocks continuous_const
          continuous_const continuous_const).matrix_reindex _ _) (fun B => blk_mem B 1) |>.comp
            continuous_fst).prodMk
          (continuous_snd.comp continuous_snd)))))
  continuous_σ n m k h := isQuotientMap_quot_mk.continuous_lift_prod_left
    (continuous_quot_mk.comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_shσ h).comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))))
  σ_base n m k h v := by
    change Quot.mk _ (a₀, shσ h ∞ v) = Quot.mk _ (a₀, ∞)
    rw [shσ_infty_left]
  σ_infty n m k h := Quot.ind fun p => Quot.sound (tsRel_wedge _ _ (Or.inr rfl) (Or.inl rfl))
  σ_zero n := Quot.ind fun ⟨a, y⟩ => by
    change Quot.mk _ (a, shσ (w := w) (rfl : n + 0 = n) y ((0 : Fin 0 → ℝ) : OnePoint _)) =
      Quot.mk _ (a, y)
    induction y using OnePoint.rec with
    | infty => rw [shσ_infty_left]; rfl
    | coe c => rw [shσ_coe, shuffle_zero]; rfl
  σ_assoc n m p k l h₁ h₂ := Quot.ind fun ⟨a', y⟩ a b => by
    change Quot.mk _ (a', shσ h₂ (shσ h₁ y a) b) = Quot.mk _ (a', shσ _ y _)
    induction y using OnePoint.rec with
    | infty => rw [shσ_infty_left, shσ_infty_left, shσ_infty_left]
    | coe c => rw [shσ_coe, shσ_coe, shσ_coe, shuffle_assoc]
  σ_equivariant n m k h B C E hE := Quot.ind fun ⟨a, y⟩ v => by
    change Quot.mk _ (a, shσ h (sphereSpectrum.act (n + w) (blk B 1) y) _) =
      Quot.mk _ (a, sphereSpectrum.act (k + w) (blk E 1) (shσ h y v))
    congr 2
    exact shσ_equivariant h B C E hE y v

variable {G K ρW A a₀}

variable [DiscreteTopology A]

/-- `g ∈ G` acting on `A ∧_K sh^W S` through `A`. -/
def tsTranslate (ha₀ : ∀ x : G × K, x • a₀ = a₀) (g : G) :
    tsSpectrum G K ρW A a₀ ⟶ tsSpectrum G K ρW A a₀ where
  f n := show TsLevel G K ρW A a₀ n → TsLevel G K ρW A a₀ n from
    Quot.lift (fun p => Quot.mk _ (((g, (1 : K)) • p.1), p.2)) (by
    rintro ⟨a, y⟩ ⟨a', y'⟩ r
    rcases tsRel_cases r with ⟨hp, hq⟩ | ⟨k, e⟩
    · refine Quot.sound (tsRel_wedge _ _ (hp.imp (fun e => ?_) id) (hq.imp (fun e => ?_) id)) <;>
        (simp only at e ⊢; rw [e, ha₀])
    · simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      refine (Quot.sound (tsRel_of ((g, (1 : K)) • a) y k)).trans ?_
      simp only
      rw [smul_smul, smul_smul, Prod.mk_mul_mk, Prod.mk_mul_mk, mul_one, one_mul, mul_one,
        one_mul])
  continuous_f n := continuous_quot_lift _ (continuous_quot_mk.comp
    ((continuous_of_discreteTopology.comp continuous_fst).prodMk continuous_snd))
  f_base n := by
    change Quot.mk _ ((g, (1 : K)) • a₀, _) = _
    rw [ha₀]
    rfl
  f_act n B := Quot.ind fun _ => rfl
  f_σ n m k h := Quot.ind fun _ _ => rfl

/-- The `G`-action on `A ∧_K sh^W S`. -/
def tsRho (ha₀ : ∀ x : G × K, x • a₀ = a₀) : G →* End (tsSpectrum G K ρW A a₀) where
  toFun := tsTranslate ha₀
  map_one' := specHom_ext fun n => by
    show ∀ x : TsLevel G K ρW A a₀ n, _
    refine Quot.ind fun p => ?_
    change Quot.mk _ (((1 : G), (1 : K)) • p.1, p.2) = Quot.mk _ p
    rw [show ((1 : G), (1 : K)) = 1 from rfl, one_smul]
  map_mul' g g' := specHom_ext fun n => by
    show ∀ x : TsLevel G K ρW A a₀ n, _
    refine Quot.ind fun p => ?_
    change Quot.mk _ ((g * g', (1 : K)) • p.1, p.2) =
      Quot.mk _ ((g, (1 : K)) • (g', (1 : K)) • p.1, p.2)
    rw [smul_smul, Prod.mk_mul_mk, mul_one]

variable [DiscreteTopology G]

/-- The orthogonal `G`-spectrum `A ▷_{K,W} S`. -/
def tsGSpectrum (ha₀ : ∀ x : G × K, x • a₀ = a₀) : OrthogonalGSpectrum.{0} G :=
  ⟨⟨tsSpectrum G K ρW A a₀, tsRho ha₀⟩, fun n => isQuotientMap_quot_mk.continuous_lift_prod_right
    (continuous_quot_mk.comp (((continuous_of_discreteTopology
      (f := fun q : G × A => (q.1, (1 : K)) • q.2)).comp
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (continuous_snd.comp continuous_snd)))⟩

/-- `A ▷_{K,W} S = A ∧_K sh^W S` as a `TwistedSmash` (Schwede, §3.5, Step 1 of Thm 3.5.10). -/
def twistedSmash (ha₀ : ∀ x : G × K, x • a₀ = a₀) :
    OrthogonalGSpectrum.TwistedSmash (G := G) ρW A a₀ (sphereK K) where
  spectrum := tsGSpectrum ha₀
  proj n p := Quot.mk (tsRel G K ρW A a₀ n) p
  isQuotientMap_proj n := isQuotientMap_quot_mk
  proj_eq_iff n p q := ⟨Quot.eqvGen_exact, Quot.eqvGen_sound⟩
  proj_smul n g p := rfl
  proj_act n B D hD p := by
    obtain rfl : D = blk B 1 := Subtype.ext hD
    rfl
  proj_structureMap m n k h v p := by
    change Quot.mk _ (p.1, sphereSpectrum.act (k + w)
        (blk (OrthogonalSpectrum.blockSwap m n k h) 1) (shσ (by omega) p.2 v)) =
      Quot.mk _ (p.1, sphereSpectrum.act (k + w)
        (OrthogonalSpectrum.blockSwap m (n + w) (k + w) (by omega))
        (sphereσ (n + w) m (k + w) (by omega) p.2 v))
    congr 2
    exact shσ_structureMap _ _ _ _ p.2 v

end TwistedSmashSpectrum

/-- The sign representation `C₂ = ℤˣ →* O(1)`, `g ↦ (g)`. -/
def signHom : ℤˣ →* O(1) where
  toFun g := ⟨Matrix.diagonal fun _ => ((g : ℤ) : ℝ), by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    rcases Int.units_eq_one_or g with rfl | rfl <;> simp⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by
    change Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
    rw [Matrix.diagonal_mul_diagonal]; simp)

/-- `C₂ × C₂` acts on `ℤ` by `(g, k) · a = g k a` (based at `0`). -/
instance signProdAction : MulAction (ℤˣ × ℤˣ) ℤ :=
  MulAction.compHom ℤ (MonoidHom.fst ℤˣ ℤˣ * MonoidHom.snd ℤˣ ℤˣ)

theorem signProd_smul_zero (x : ℤˣ × ℤˣ) : x • (0 : ℤ) = 0 :=
  smul_zero (A := ℤ) ((MonoidHom.fst ℤˣ ℤˣ * MonoidHom.snd ℤˣ ℤˣ) x)

/-- `ℤ ▷_{C₂,σ} S = ℤ ∧_{C₂} sh^σ S`: the based `C₂ × C₂`-set `ℤ = S⁰ ∨ ⋁_{m ≥ 1} C₂₊` (sign
action) smashed over `C₂` with the shift of the sphere spectrum by the sign representation. -/
def twistedSmashSign :
    OrthogonalGSpectrum.TwistedSmash (G := ℤˣ) signHom ℤ 0 (sphereK ℤˣ) :=
  twistedSmash signProd_smul_zero

end HT.Witnesses.AlgebraicTopology.Spectrum.Equivariant.Wirthmuller
