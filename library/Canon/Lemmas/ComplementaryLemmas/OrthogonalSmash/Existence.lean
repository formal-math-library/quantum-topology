/-
Every two orthogonal spectra have a smash product.
-/
import Canon.AlgebraicTopology.Spectrum.Orthogonal.SmashProduct
import Canon.Lemmas.AlgebraicTopology.Spectrum.OrthogonalHom
import Canon.Lemmas.ComplementaryLemmas.OrthogonalSmash.KProduct
import Canon.Topology.Category.CompactlyGenerated.PointedClosed

/-!
# Existence of smash products of orthogonal spectra

A smash product of two orthogonal spectra `X` and `Y` consists of the expressions `C · i(x, y)` with
an orthogonal matrix `C` and points `x`, `y` of levels of `X` and `Y`.  Two expressions are equal if
every bimorphism from `(X, Y)` to a spectrum with compactly generated weak Hausdorff levels gives
them the same value.

## Main definitions

* `smashProduct`: a smash product of two orthogonal spectra.
-/

universe u

open CategoryTheory KTop OnePoint OrthogonalSpectrum Topology

namespace ComplementaryLemmas.OrthogonalSmash

variable {X Y Z : OrthogonalSpectrum.{u}}

/-- The block sum `C ⊕ D ∈ O(l)` for `C ∈ O(k)`, `D ∈ O(p)` and `k + p = l`. -/
def blockSum {k p l : ℕ} (h : k + p = l) (C : Matrix.orthogonalGroup (Fin k) ℝ)
    (D : Matrix.orthogonalGroup (Fin p) ℝ) : Matrix.orthogonalGroup (Fin l) ℝ :=
  ⟨Matrix.reindex (finSumFinEquiv.trans (finCongr h)) (finSumFinEquiv.trans (finCongr h))
    (Matrix.fromBlocks C.1 0 0 D.1), by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_reindex,
      Matrix.fromBlocks_conjTranspose, Matrix.reindex_apply, Matrix.reindex_apply,
      Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
    simp only [← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff.1 C.2,
      Matrix.mem_unitaryGroup_iff.1 D.2, Matrix.conjTranspose_zero, Matrix.zero_mul,
      Matrix.mul_zero, add_zero, zero_add, Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]⟩

/-- The block sum `C ⊕ 1 ∈ O(l)` for `C ∈ O(k)` and `k + p = l`. -/
def extend {k p l : ℕ} (h : k + p = l) (C : Matrix.orthogonalGroup (Fin k) ℝ) :
    Matrix.orthogonalGroup (Fin l) ℝ :=
  blockSum h C (1 : Matrix.orthogonalGroup (Fin p) ℝ)

theorem continuous_extend {k p l : ℕ} (h : k + p = l) : Continuous (extend h) :=
  Continuous.subtype_mk ((continuous_subtype_val.matrix_fromBlocks continuous_const
    continuous_const continuous_const).matrix_reindex _ _) _

/-- `σ(C · z, v) = (C ⊕ 1) · σ(z, v)`. -/
theorem σ_act {k p l : ℕ} (h : k + p = l) (C : Matrix.orthogonalGroup (Fin k) ℝ) (z : Z.X k)
    (v : OnePoint (Fin p → ℝ)) :
    Z.σ k p l h (Z.act k C z) v = Z.act l (extend h C) (Z.σ k p l h z v) := by
  have e : OnePoint.map
      ((1 : Matrix.orthogonalGroup (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ).mulVec v = v := by
    induction v using OnePoint.rec <;>
      simp only [OneMemClass.coe_one, map_infty, map_some, Matrix.one_mulVec]
  have := Z.σ_equivariant k p l h C 1 (extend h C) rfl z v
  rwa [e] at this

variable (X Y) in
/-- The expressions `C · i(x, y)` at level `k`: `x ∈ X(n)` and `y ∈ Y(m)` with `n + m = k`, the pair
`(x, y)` in the compactly generated product, and `C ∈ O(k)`. -/
abbrev Word (k : ℕ) : Type u :=
  Σ d : {d : ℕ × ℕ // d.1 + d.2 = k}, Matrix.orthogonalGroup (Fin k) ℝ ×
    WithGeneratedByTopology KTest.{u} (X.X d.1.1 × Y.X d.1.2)

/-- The value `C · b(x, y)` of an expression under a bimorphism. -/
def eval (b : Bimorphism X Y Z) {k : ℕ} (w : Word X Y k) : Z.X k :=
  Z.act k w.2.1 (b.map w.1.1.1 w.1.1.2 k w.1.2 (fromK w.2.2).1 (fromK w.2.2).2)

theorem continuous_eval (b : Bimorphism X Y Z) (k : ℕ) :
    Continuous (eval b : Word X Y k → Z.X k) :=
  continuous_sigma fun d => (Z.continuous_act k).comp (continuous_fst.prodMk
    ((continuous_comp_fromK _ (b.continuous_map d.1.1 d.1.2 k d.2)).comp continuous_snd))

variable (X Y) in
/-- Two expressions are identified when every bimorphism from `(X, Y)` to a spectrum with compactly
generated weak Hausdorff levels gives them the same value. -/
def wordSetoid (k : ℕ) : Setoid (Word X Y k) where
  r w w' := ∀ Z : OrthogonalSpectrum.{u}, HasConvenientLevels Z →
    ∀ b : Bimorphism X Y Z, eval b w = eval b w'
  iseqv := ⟨fun _ _ _ _ => rfl, fun h Z hZ b => (h Z hZ b).symm,
    fun h h' Z hZ b => (h Z hZ b).trans (h' Z hZ b)⟩

variable (X Y) in
/-- The level `k` of the smash product. -/
abbrev Level (k : ℕ) : Type u := Quotient (wordSetoid X Y k)

/-- `C' · (C · i(x, y))`. -/
def actWord {k : ℕ} (C : Matrix.orthogonalGroup (Fin k) ℝ) (w : Word X Y k) : Word X Y k :=
  ⟨w.1, C * w.2.1, w.2.2⟩

/-- `σ(C · i(x, y), v) = (C ⊕ 1) · i(x, σ(y, v))`. -/
def σWord {k p l : ℕ} (h : k + p = l) (w : Word X Y k) (v : OnePoint (Fin p → ℝ)) : Word X Y l :=
  ⟨⟨(w.1.1.1, w.1.1.2 + p), by have := w.1.2; omega⟩, extend h w.2.1,
    toK ((fromK w.2.2).1, Y.σ _ p _ rfl (fromK w.2.2).2 v)⟩

variable (X Y) in
/-- `i(∗, ∗)`. -/
def baseWord (k : ℕ) : Word X Y k := ⟨⟨(0, k), Nat.zero_add k⟩, 1, toK (X.base 0, Y.base k)⟩

/-- `i(x, y)`. -/
def pairWord {n m k : ℕ} (h : n + m = k) (x : X.X n) (y : Y.X m) : Word X Y k :=
  ⟨⟨(n, m), h⟩, 1, toK (x, y)⟩

variable (b : Bimorphism X Y Z)

theorem eval_actWord {k : ℕ} (C : Matrix.orthogonalGroup (Fin k) ℝ) (w : Word X Y k) :
    eval b (actWord C w) = Z.act k C (eval b w) :=
  Z.act_mul k C w.2.1 _

theorem eval_σWord {k p l : ℕ} (h : k + p = l) (w : Word X Y k) (v : OnePoint (Fin p → ℝ)) :
    eval b (σWord h w v) = Z.σ k p l h (eval b w) v := by
  rw [eval, eval, σ_act]
  exact congrArg _ (b.map_σ_right _ _ _ _ _ _ rfl _ w.1.2 h _ _ _)

theorem eval_baseWord (k : ℕ) : eval b (baseWord X Y k) = Z.base k :=
  (congrArg _ (b.map_base _ _ _ _ (X.base 0) (Y.base k)).1).trans (Z.act_base k 1)

theorem eval_pairWord {n m k : ℕ} (h : n + m = k) (x : X.X n) (y : Y.X m) :
    eval b (pairWord h x y) = b.map n m k h x y :=
  Z.act_one k _

/-- A map on `(⨿ᵢ Sᵢ) × L` that is continuous on each `Sᵢ × L` is continuous. -/
theorem continuous_sigma_prod {ι L W : Type*} {S : ι → Type*} [∀ i, TopologicalSpace (S i)]
    [TopologicalSpace L] [TopologicalSpace W] {F : (Σ i, S i) × L → W}
    (h : ∀ i, Continuous fun p : S i × L => F (⟨i, p.1⟩, p.2)) : Continuous F := by
  rw [← (Homeomorph.sigmaProdDistrib (X := S) (Y := L)).symm.comp_continuous_iff']
  exact continuous_sigma h

theorem continuous_actWord (k : ℕ) :
    Continuous fun p : Word X Y k × Matrix.orthogonalGroup (Fin k) ℝ => actWord p.2 p.1 :=
  continuous_sigma_prod fun _ => continuous_sigmaMk.comp
    ((continuous_snd.mul continuous_fst.fst).prodMk continuous_fst.snd)

theorem continuous_σWord {k p l : ℕ} (h : k + p = l) :
    Continuous fun q : Word X Y k × OnePoint (Fin p → ℝ) => σWord h q.1 q.2 := by
  refine continuous_sigma_prod fun d => ?_
  have hd : d.1.1 + (d.1.2 + p) = l := by have := d.2; omega
  refine (continuous_sigmaMk (σ := fun d : {d : ℕ × ℕ // d.1 + d.2 = l} =>
    Matrix.orthogonalGroup (Fin l) ℝ × WithGeneratedByTopology KTest.{u} (X.X d.1.1 × Y.X d.1.2))
      (i := ⟨(d.1.1, d.1.2 + p), hd⟩)).comp ?_
  exact ((continuous_extend h).comp continuous_fst.fst).prodMk
    ((continuous_kify_prod (T := X.X d.1.1 × Y.X d.1.2) (T' := X.X d.1.1 × Y.X (d.1.2 + p))
      (g := fun q => (q.1.1, Y.σ _ p _ rfl q.1.2 q.2)) fun K f =>
        (f.continuous.comp continuous_fst).fst.prodMk ((Y.continuous_σ _ p _ rfl).comp
          ((f.continuous.comp continuous_fst).snd.prodMk continuous_snd))).comp
      (continuous_fst.snd.prodMk continuous_snd))

variable (X Y) in
/-- The spectrum `X ∧ Y` of the expressions `C · i(x, y)`. -/
def smash : OrthogonalSpectrum.{u} where
  X k := Level X Y k
  base k := ⟦baseWord X Y k⟧
  act k C := Quotient.map (actWord C) fun _ _ h Z hZ b => by
    rw [eval_actWord, eval_actWord, h Z hZ b]
  σ k p l h z v := Quotient.map (σWord h · v) (fun _ _ h Z hZ b => by
    simp only [eval_σWord, h Z hZ b]) z
  act_one k := Quotient.ind fun w => Quotient.sound fun Z _ b => by rw [eval_actWord, Z.act_one]
  act_mul k A B := Quotient.ind fun w => Quotient.sound fun Z _ b => by
    simp only [eval_actWord, Z.act_mul]
  act_base k A := Quotient.sound fun Z _ b => by rw [eval_actWord, eval_baseWord, Z.act_base]
  continuous_act k := by
    have := compactSpace_orthogonalGroup k
    exact isQuotientMap_quotient_mk'.continuous_lift_prod_right
      (continuous_quotient_mk'.comp ((continuous_actWord k).comp continuous_swap))
  continuous_σ k p l h := isQuotientMap_quotient_mk'.continuous_lift_prod_left
    (continuous_quotient_mk'.comp (continuous_σWord h))
  σ_base k p l h v := Quotient.sound fun Z _ b => by
    simp only [eval_σWord, eval_baseWord, Z.σ_base]
  σ_infty k p l h := Quotient.ind fun w => Quotient.sound fun Z _ b => by
    simp only [eval_σWord, eval_baseWord, Z.σ_infty]
  σ_zero k := Quotient.ind fun w => Quotient.sound fun Z _ b => by
    simp only [eval_σWord, Z.σ_zero]
  σ_assoc k p q l r h₁ h₂ := Quotient.ind fun w a c => Quotient.sound fun Z _ b => by
    simp only [eval_σWord]
    exact Z.σ_assoc k p q l r h₁ h₂ _ a c
  σ_equivariant k p l h A B C hC := Quotient.ind fun w v => Quotient.sound fun Z _ b => by
    simp only [eval_σWord, eval_actWord]
    exact Z.σ_equivariant k p l h A B C hC _ v

variable (X Y) in
/-- The universal bimorphism `i : (X, Y) → X ∧ Y`. -/
def pairing : Bimorphism X Y (smash X Y) where
  map n m k h x y := ⟦pairWord h x y⟧
  continuous_map n m k h K f := by
    refine continuous_quotient_mk'.comp ((continuous_sigmaMk
      (σ := fun d : {d : ℕ × ℕ // d.1 + d.2 = k} => Matrix.orthogonalGroup (Fin k) ℝ ×
        WithGeneratedByTopology KTest.{u} (X.X d.1.1 × Y.X d.1.2)) (i := ⟨(n, m), h⟩)).comp
      (continuous_const.prodMk ?_))
    exact (IsGeneratedBy.equiv_symm_comp_continuous_iff (X := KTest.{u})
      (fun z : KTest.{u} K => f z)).2 f.continuous
  map_base n m k h x y := ⟨Quotient.sound fun Z _ b => by
      rw [eval_pairWord, eval_baseWord, (b.map_base n m k h x y).1],
    Quotient.sound fun Z _ b => by rw [eval_pairWord, eval_baseWord, (b.map_base n m k h x y).2]⟩
  map_equivariant n m k h A B C hC x y := Quotient.sound fun Z _ b => by
    rw [eval_actWord, eval_pairWord, eval_pairWord, b.map_equivariant n m k h A B C hC]
  map_σ_right n m p q k l h₁ h₂ h₃ h₄ x y v := Quotient.sound fun Z _ b => by
    simp only [eval_σWord, eval_pairWord, b.map_σ_right n m p q k l h₁ h₂ h₃ h₄]
  map_σ_left n m p q k l h₁ h₂ h₃ h₄ C hC x y v := Quotient.sound fun Z _ b => by
    simp only [eval_actWord, eval_σWord, eval_pairWord, b.map_σ_left n m p q k l h₁ h₂ h₃ h₄ C hC]

variable (X Y) in
theorem isGeneratedBy_word (k : ℕ) : IsGeneratedBy KTest.{u} (Word X Y k) := by
  have : ∀ d : {d : ℕ × ℕ // d.1 + d.2 = k}, IsGeneratedBy KTest.{u}
      (Matrix.orthogonalGroup (Fin k) ℝ ×
        WithGeneratedByTopology KTest.{u} (X.X d.1.1 × Y.X d.1.2)) := fun d => by
    have := compactSpace_orthogonalGroup k
    have := isGeneratedBy_prod_compact
      (WithGeneratedByTopology KTest.{u} (X.X d.1.1 × Y.X d.1.2))
      (Matrix.orthogonalGroup (Fin k) ℝ)
    exact (Homeomorph.prodComm _ _).isQuotientMap.isGeneratedBy
  infer_instance

variable (X Y) in
/-- The levels of `X ∧ Y` are compactly generated and weak Hausdorff. -/
theorem hasConvenientLevels_smash : HasConvenientLevels (smash X Y) := by
  have hl : ∀ k, IsGeneratedBy KTest.{u} (Level X Y k) := fun k => by
    have := isGeneratedBy_word X Y k
    infer_instance
  refine fun k => ⟨(KTop.isGeneratedBy_iff _).1 (hl k), ?_⟩
  let I := Σ Z : OrthogonalSpectrum.{u}, {_b : Bimorphism X Y Z // HasConvenientLevels Z}
  have hI : ∀ i : I, IsGeneratedBy KTest.{u} (i.1.X k) := fun i =>
    (KTop.isGeneratedBy_iff _).2 (i.2.2 k).1
  exact KTopStar.wh_of_jointly_injective (X := GeneratedByTopCat.of (Level X Y k)) (ι := I)
    (C := fun i => GeneratedByTopCat.of (i.1.X k)) (fun i => (i.2.2 k).2)
    (fun i => KTop.mk (Quotient.lift (eval i.2.1) fun _ _ h => h i.1 i.2.2 i.2.1)
      ((continuous_eval i.2.1 k).quotient_lift _))
    (Quotient.ind fun w => Quotient.ind fun w' h => Quotient.sound fun Z hZ b => h ⟨Z, b, hZ⟩)

/-- The morphism `X ∧ Y ⟶ Z` of a bimorphism `b : (X, Y) → Z`: `C · i(x, y) ↦ C · b(x, y)`. -/
def desc (hZ : HasConvenientLevels Z) : smash X Y ⟶ Z where
  f _ := Quotient.lift (eval b) fun _ _ h => h Z hZ b
  continuous_f k := (continuous_eval b k).quotient_lift _
  f_base := eval_baseWord b
  f_act _ C := Quotient.ind (eval_actWord b C)
  f_σ _ _ _ h := Quotient.ind (eval_σWord b h)

/-- Bimorphisms with the same maps are equal. -/
theorem bimorphism_ext {b b' : Bimorphism X Y Z} (h : b.map = b'.map) : b = b' := by
  obtain ⟨f, _, _, _, _, _⟩ := b
  obtain ⟨g, _, _, _, _, _⟩ := b'
  cases h
  rfl

theorem pairing_postcomp_desc (hZ : HasConvenientLevels Z) :
    (pairing X Y).postcomp (desc b hZ) = b :=
  bimorphism_ext (funext fun _ => funext fun _ => funext fun _ => funext fun h => funext fun x =>
    funext fun y => eval_pairWord b h x y)

/-- Morphisms out of `X ∧ Y` are determined by their bimorphisms. -/
theorem smash_hom_ext {φ ψ : smash X Y ⟶ Z}
    (h : (pairing X Y).postcomp φ = (pairing X Y).postcomp ψ) : φ = ψ := by
  refine OrthogonalSpectrum.hom_ext (funext fun k => funext (Quotient.ind fun w => ?_))
  have e : (⟦w⟧ : Level X Y k) = (smash X Y).act k w.2.1
      ((pairing X Y).map _ _ k w.1.2 (fromK w.2.2).1 (fromK w.2.2).2) :=
    Quotient.sound fun Z _ b => by rw [eval_actWord, eval_pairWord, eval]
  have h' := congrArg (fun b => b.map _ _ k w.1.2 (fromK w.2.2).1 (fromK w.2.2).2) h
  rw [e, φ.f_act, ψ.f_act]
  exact congrArg _ h'

variable (X Y) in
/-- Every two orthogonal spectra have a smash product. -/
def smashProduct : OrthogonalSpectrum.SmashProduct X Y where
  spectrum := smash X Y
  convenient := hasConvenientLevels_smash X Y
  ι := pairing X Y
  universal _ hZ := ⟨fun _ _ => smash_hom_ext, fun b => ⟨desc b hZ, pairing_postcomp_desc b hZ⟩⟩

end ComplementaryLemmas.OrthogonalSmash
