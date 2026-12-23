import Canon.Lemmas.BarNatan.GradedCube
import Canon.Lemmas.BarNatan.ReducedMatrix

/-!
# Heights, degrees and renamings for matrices of cobordisms

Three tools for the chain maps `(1 - h d) ι (1 - d' h')` of the Reidemeister moves, which are
matrices of morphisms of `Cob3l k` between formal direct sums of smoothings.

* `BarNatan.MatShift`: a matrix raises a height function on the summands by a fixed amount;
  such matrices compose, and their heights add up.
* `BarNatan.MatDeg`: the entries of a matrix are homogeneous, of a degree that makes up for the
  difference of the heights of the two summands, up to a fixed amount.
* `BarNatan.IsMatReduction`: the properties that make `(1 - h d) ι (1 - d' h')` and its mirror
  image into mutually inverse homotopy equivalences of degree `0`; they are carried along
  isomorphisms of the summands that are homogeneous of degree `0` and commute with the
  matrices (`BarNatan.IsMatReduction.transfer`), for instance from the smoothings of a diagram
  to models of these smoothings.
-/

open CategoryTheory

namespace BarNatan

universe v u

section Diag

variable {C : Type u} [Category.{v} C] [Preadditive C] {S : Type} [Fintype S] [DecidableEq S]
  {A B : S → C}

/-- The diagonal matrix of a family of morphisms. -/
def Mat_.diag (f : ∀ s, A s ⟶ B s) : (⟨S, A⟩ : Mat_ C) ⟶ ⟨S, B⟩ :=
  fun s t => if h : s = t then f s ≫ eqToHom (congrArg B h) else 0

/-- A diagonal matrix followed by a matrix. -/
theorem Mat_.diag_comp_apply (f : ∀ s, A s ⟶ B s) {N : Mat_ C} (M : (⟨S, B⟩ : Mat_ C) ⟶ N)
    (s : S) (j : N.ι) : (Mat_.diag f ≫ M) s j = f s ≫ M s j := by
  rw [Mat_.comp_apply, Finset.sum_eq_single s]
  · simp [Mat_.diag]
  · intro t _ ht
    simp [Mat_.diag, Ne.symm ht]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- A matrix followed by a diagonal matrix. -/
theorem Mat_.comp_diag_apply {N : Mat_ C} (M : N ⟶ (⟨S, A⟩ : Mat_ C)) (f : ∀ s, A s ⟶ B s)
    (i : N.ι) (t : S) : (M ≫ Mat_.diag f) i t = M i t ≫ f t := by
  rw [Mat_.comp_apply, Finset.sum_eq_single t]
  · simp [Mat_.diag]
  · intro s _ hs
    simp [Mat_.diag, hs]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The diagonal matrix of the identities is the identity. -/
theorem Mat_.diag_id : Mat_.diag (fun s => 𝟙 (A s)) = 𝟙 (⟨S, A⟩ : Mat_ C) := by
  ext s t
  by_cases h : s = t
  · subst h
    rw [Mat_.id_apply_self]
    simp [Mat_.diag]
  · rw [Mat_.id_apply_of_ne _ _ _ h]
    simp [Mat_.diag, h]

/-- The composite of two diagonal matrices is diagonal. -/
theorem Mat_.diag_comp_diag {D : S → C} (f : ∀ s, A s ⟶ B s) (g : ∀ s, B s ⟶ D s) :
    Mat_.diag f ≫ Mat_.diag g = Mat_.diag fun s => f s ≫ g s := by
  ext s t
  rw [Mat_.diag_comp_apply]
  by_cases h : s = t
  · subst h
    simp [Mat_.diag]
  · simp [Mat_.diag, h]

/-- The diagonal matrix of a family of isomorphisms, as an isomorphism. -/
def Mat_.diagIso (I : ∀ s, A s ≅ B s) : (⟨S, A⟩ : Mat_ C) ≅ ⟨S, B⟩ where
  hom := Mat_.diag fun s => (I s).hom
  inv := Mat_.diag fun s => (I s).inv
  hom_inv_id := by
    rw [Mat_.diag_comp_diag]
    simp only [Iso.hom_inv_id]
    exact Mat_.diag_id
  inv_hom_id := by
    rw [Mat_.diag_comp_diag]
    simp only [Iso.inv_hom_id]
    exact Mat_.diag_id

variable {S' : Type} [Fintype S'] [DecidableEq S'] {A' B' : S' → C}

/-- Two matrices are intertwined by two diagonal matrices as soon as their entries are. -/
theorem Mat_.comp_diag_eq_diag_comp (f : ∀ s, A s ⟶ B s) (f' : ∀ t, A' t ⟶ B' t)
    (M : (⟨S, A⟩ : Mat_ C) ⟶ ⟨S', A'⟩) (N : (⟨S, B⟩ : Mat_ C) ⟶ ⟨S', B'⟩)
    (h : ∀ s t, M s t ≫ f' t = f s ≫ N s t) : M ≫ Mat_.diag f' = Mat_.diag f ≫ N := by
  ext s t
  rw [Mat_.comp_diag_apply, Mat_.diag_comp_apply, h]

end Diag

section Intertwine

variable {𝒜 : Type*} [Category 𝒜] [Preadditive 𝒜] {A B A₁ B₁ : 𝒜}

/-- The morphism `(1 - h D) ι (1 - D' h')` is carried along morphisms that intertwine its five
ingredients. -/
theorem reducedHom_comp_eq {D h : A ⟶ A} {D' h' : B ⟶ B} {ι : A ⟶ B} {D₁ h₁ : A₁ ⟶ A₁}
    {D₁' h₁' : B₁ ⟶ B₁} {ι₁ : A₁ ⟶ B₁} (u : A ⟶ A₁) (u' : B ⟶ B₁) (hD : D ≫ u = u ≫ D₁)
    (hh : h ≫ u = u ≫ h₁) (hD' : D' ≫ u' = u' ≫ D₁') (hh' : h' ≫ u' = u' ≫ h₁')
    (hι : ι ≫ u' = u ≫ ι₁) :
    reducedHom D h D' h' ι ≫ u' = u ≫ reducedHom D₁ h₁ D₁' h₁' ι₁ := by
  have e1 : (𝟙 B - D' ≫ h') ≫ u' = u' ≫ (𝟙 B₁ - D₁' ≫ h₁') := by
    rw [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.comp_id,
      Category.assoc, hh', ← Category.assoc, hD', Category.assoc]
  have e2 : (𝟙 A - h ≫ D) ≫ u = u ≫ (𝟙 A₁ - h₁ ≫ D₁) := by
    rw [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.comp_id,
      Category.assoc, hD, ← Category.assoc, hh, Category.assoc]
  unfold reducedHom
  rw [Category.assoc, Category.assoc, e1, ← Category.assoc ι, hι, Category.assoc,
    ← Category.assoc, e2, Category.assoc]

end Intertwine

section Shift

variable {C : Type u} [Category.{v} C] [Preadditive C] {S S' S'' : Type} [Fintype S]
  [Fintype S'] [Fintype S''] {X : S → C} {Y : S' → C} {Z : S'' → C}

/-- The matrix `A` raises heights by `d`: its entry from `s` to `t` vanishes unless the height
of `t` is the height of `s` plus `d`. -/
def MatShift (η : S → ℤ) (η' : S' → ℤ) (d : ℤ) (A : (⟨S, X⟩ : Mat_ C) ⟶ ⟨S', Y⟩) : Prop :=
  ∀ s t, η' t ≠ η s + d → A s t = 0

variable {η : S → ℤ} {η' : S' → ℤ} {η'' : S'' → ℤ} {d d' : ℤ}

theorem MatShift.comp {A : (⟨S, X⟩ : Mat_ C) ⟶ ⟨S', Y⟩} {B : (⟨S', Y⟩ : Mat_ C) ⟶ ⟨S'', Z⟩}
    (hA : MatShift η η' d A) (hB : MatShift η' η'' d' B) : MatShift η η'' (d + d') (A ≫ B) := by
  intro s u hsu
  rw [Mat_.comp_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  by_cases h : η' t = η s + d
  · rw [hB t u (fun h' => hsu (by rw [h', h, add_assoc])), Limits.comp_zero]
  · rw [hA s t h, Limits.zero_comp]

theorem MatShift.sub {A B : (⟨S, X⟩ : Mat_ C) ⟶ ⟨S', Y⟩} (hA : MatShift η η' d A)
    (hB : MatShift η η' d B) : MatShift η η' d (A - B) := by
  intro s t h
  rw [Mat_.sub_apply', hA s t h, hB s t h, sub_zero]

theorem MatShift.id : MatShift η η 0 (𝟙 (⟨S, X⟩ : Mat_ C)) := by
  intro s t h
  exact Mat_.id_apply_of_ne _ _ _ fun hst => h (by rw [hst, add_zero])

theorem MatShift.zero : MatShift η η' d (0 : (⟨S, X⟩ : Mat_ C) ⟶ ⟨S', Y⟩) :=
  fun _ _ _ => rfl

theorem MatShift.congr {A : (⟨S, X⟩ : Mat_ C) ⟶ ⟨S', Y⟩} (hA : MatShift η η' d A)
    (h : d = d') : MatShift η η' d' A :=
  h ▸ hA

/-- The matrix `(1 - h D) ι (1 - D' h')` raises heights as `ι` does, when `D` and `D'` raise
them by one and `h` and `h'` lower them by one. -/
theorem MatShift.reducedHom {D h : (⟨S, X⟩ : Mat_ C) ⟶ ⟨S, X⟩}
    {D' h' : (⟨S', Y⟩ : Mat_ C) ⟶ ⟨S', Y⟩} {ι : (⟨S, X⟩ : Mat_ C) ⟶ ⟨S', Y⟩}
    (hD : MatShift η η 1 D) (hh : MatShift η η (-1) h) (hD' : MatShift η' η' 1 D')
    (hh' : MatShift η' η' (-1) h') (hι : MatShift η η' d ι) :
    MatShift η η' d (reducedHom D h D' h' ι) :=
  ((MatShift.id.sub ((hh.comp hD).congr (by norm_num))).comp
    (hι.comp (MatShift.id.sub ((hD'.comp hh').congr (by norm_num))))).congr (by ring)

end Shift

section Deg

variable {k : ℕ} {S S' S'' : Type} [Fintype S] [Fintype S'] [Fintype S''] {X : S → Smoothing k}
  {Y : S' → Smoothing k} {Z : S'' → Smoothing k}

/-- The entries of the matrix `A` are homogeneous, the entry from `s` to `t` of the degree
`η s - η' t + d`: up to `d`, the degree makes up for the difference of the heights. -/
def MatDeg (X : S → Smoothing k) (Y : S' → Smoothing k) (η : S → ℤ) (η' : S' → ℤ) (d : ℤ)
    (A : (⟨S, fun s => Cob3l.of (X s)⟩ : Mat_ (Cob3l k)) ⟶ ⟨S', fun t => Cob3l.of (Y t)⟩) :
    Prop :=
  ∀ s t, A s t ∈ Cob3l.homogeneous (X s) (Y t) (η s - η' t + d)

variable {η : S → ℤ} {η' : S' → ℤ} {η'' : S'' → ℤ} {d d' : ℤ}

theorem MatDeg.comp
    {A : (⟨S, fun s => Cob3l.of (X s)⟩ : Mat_ (Cob3l k)) ⟶ ⟨S', fun t => Cob3l.of (Y t)⟩}
    {B : (⟨S', fun t => Cob3l.of (Y t)⟩ : Mat_ (Cob3l k)) ⟶ ⟨S'', fun u => Cob3l.of (Z u)⟩}
    (hA : MatDeg X Y η η' d A) (hB : MatDeg Y Z η' η'' d' B) :
    MatDeg X Z η η'' (d + d') (A ≫ B) := by
  intro s u
  rw [Mat_.comp_apply]
  refine sum_mem fun t _ => ?_
  have h := Cob3l.comp_mem_homogeneous (hA s t) (hB t u)
  have e : η s - η' t + d + (η' t - η'' u + d') = η s - η'' u + (d + d') := by ring
  rw [e] at h
  exact h

theorem MatDeg.sub
    {A B : (⟨S, fun s => Cob3l.of (X s)⟩ : Mat_ (Cob3l k)) ⟶ ⟨S', fun t => Cob3l.of (Y t)⟩}
    (hA : MatDeg X Y η η' d A) (hB : MatDeg X Y η η' d B) : MatDeg X Y η η' d (A - B) :=
  fun s t => sub_mem (hA s t) (hB s t)

theorem MatDeg.id : MatDeg X X η η 0 (𝟙 (⟨S, fun s => Cob3l.of (X s)⟩ : Mat_ (Cob3l k))) := by
  intro s t
  by_cases h : s = t
  · subst h
    rw [Mat_.id_apply_self, sub_self, add_zero]
    exact Cob3l.id_mem_homogeneous _
  · rw [Mat_.id_apply_of_ne _ _ _ h]
    exact zero_mem _

theorem MatDeg.zero : MatDeg X Y η η' d
    (0 : (⟨S, fun s => Cob3l.of (X s)⟩ : Mat_ (Cob3l k)) ⟶ ⟨S', fun t => Cob3l.of (Y t)⟩) :=
  fun _ _ => zero_mem _

theorem MatDeg.congr
    {A : (⟨S, fun s => Cob3l.of (X s)⟩ : Mat_ (Cob3l k)) ⟶ ⟨S', fun t => Cob3l.of (Y t)⟩}
    (hA : MatDeg X Y η η' d A) (h : d = d') : MatDeg X Y η η' d' A :=
  h ▸ hA

/-- The entries of `(1 - h D) ι (1 - D' h')` are homogeneous like those of `ι`, when the
entries of `D`, `h`, `D'` and `h'` are homogeneous of the degree that makes up for the
heights. -/
theorem MatDeg.reducedHom
    {D h : (⟨S, fun s => Cob3l.of (X s)⟩ : Mat_ (Cob3l k)) ⟶ ⟨S, fun s => Cob3l.of (X s)⟩}
    {D' h' : (⟨S', fun t => Cob3l.of (Y t)⟩ : Mat_ (Cob3l k)) ⟶ ⟨S', fun t => Cob3l.of (Y t)⟩}
    {ι : (⟨S, fun s => Cob3l.of (X s)⟩ : Mat_ (Cob3l k)) ⟶ ⟨S', fun t => Cob3l.of (Y t)⟩}
    (hD : MatDeg X X η η 0 D) (hh : MatDeg X X η η 0 h) (hD' : MatDeg Y Y η' η' 0 D')
    (hh' : MatDeg Y Y η' η' 0 h') (hι : MatDeg X Y η η' d ι) :
    MatDeg X Y η η' d (reducedHom D h D' h' ι) :=
  ((MatDeg.id.sub ((hh.comp hD).congr (by norm_num))).comp
    (hι.comp (MatDeg.id.sub ((hD'.comp hh').congr (by norm_num))))).congr (by ring)

end Deg

section Reduction

variable {k : ℕ} {S S' : Type} [Fintype S] [Fintype S'] {X Y : S → Smoothing k}
  {X' Y' : S' → Smoothing k}

/-- **The matrices `(1 - h D) ι (1 - D' h')` and `(1 - h' D') ι' (1 - D h)` are mutually
inverse homotopy equivalences of degree `0`**: they commute with the differentials `D` and
`D'`, their composites are `1 - D h - h D` and `1 - D' h' - h' D'`, they raise the heights `η`,
`η'` of the summands by `δ` and by `-δ`, and their entries are homogeneous of the degrees that
make up for the heights, up to `δ`. -/
structure IsMatReduction (X : S → Smoothing k) (X' : S' → Smoothing k) (η : S → ℤ)
    (η' : S' → ℤ) (δ : ℤ)
    (D h : (⟨S, fun s => Cob3l.of (X s)⟩ : Mat_ (Cob3l k)) ⟶ ⟨S, fun s => Cob3l.of (X s)⟩)
    (D' h' : (⟨S', fun t => Cob3l.of (X' t)⟩ : Mat_ (Cob3l k)) ⟶ ⟨S', fun t => Cob3l.of (X' t)⟩)
    (ι : (⟨S, fun s => Cob3l.of (X s)⟩ : Mat_ (Cob3l k)) ⟶ ⟨S', fun t => Cob3l.of (X' t)⟩)
    (ι' : (⟨S', fun t => Cob3l.of (X' t)⟩ : Mat_ (Cob3l k)) ⟶ ⟨S, fun s => Cob3l.of (X s)⟩) :
    Prop where
  comm_hom : D ≫ reducedHom D h D' h' ι = reducedHom D h D' h' ι ≫ D'
  comm_inv : D' ≫ reducedHom D' h' D h ι' = reducedHom D' h' D h ι' ≫ D
  hom_inv : reducedHom D h D' h' ι ≫ reducedHom D' h' D h ι' = 𝟙 _ - D ≫ h - h ≫ D
  inv_hom : reducedHom D' h' D h ι' ≫ reducedHom D h D' h' ι = 𝟙 _ - D' ≫ h' - h' ≫ D'
  shift_hom : MatShift η η' δ (reducedHom D h D' h' ι)
  shift_inv : MatShift η' η (-δ) (reducedHom D' h' D h ι')
  deg_hom : MatDeg X X' η η' δ (reducedHom D h D' h' ι)
  deg_inv : MatDeg X' X η' η (-δ) (reducedHom D' h' D h ι')

variable {η : S → ℤ} {η' : S' → ℤ} {δ : ℤ}
  {D h : (⟨S, fun s => Cob3l.of (X s)⟩ : Mat_ (Cob3l k)) ⟶ ⟨S, fun s => Cob3l.of (X s)⟩}
  {D' h' : (⟨S', fun t => Cob3l.of (X' t)⟩ : Mat_ (Cob3l k)) ⟶ ⟨S', fun t => Cob3l.of (X' t)⟩}
  {ι : (⟨S, fun s => Cob3l.of (X s)⟩ : Mat_ (Cob3l k)) ⟶ ⟨S', fun t => Cob3l.of (X' t)⟩}
  {ι' : (⟨S', fun t => Cob3l.of (X' t)⟩ : Mat_ (Cob3l k)) ⟶ ⟨S, fun s => Cob3l.of (X s)⟩}
  {D₁ h₁ : (⟨S, fun s => Cob3l.of (Y s)⟩ : Mat_ (Cob3l k)) ⟶ ⟨S, fun s => Cob3l.of (Y s)⟩}
  {D₁' h₁' : (⟨S', fun t => Cob3l.of (Y' t)⟩ : Mat_ (Cob3l k)) ⟶
    ⟨S', fun t => Cob3l.of (Y' t)⟩}
  {ι₁ : (⟨S, fun s => Cob3l.of (Y s)⟩ : Mat_ (Cob3l k)) ⟶ ⟨S', fun t => Cob3l.of (Y' t)⟩}
  {ι₁' : (⟨S', fun t => Cob3l.of (Y' t)⟩ : Mat_ (Cob3l k)) ⟶ ⟨S, fun s => Cob3l.of (Y s)⟩}

/-- The two sides of a reduction may be exchanged. -/
theorem IsMatReduction.symm (R : IsMatReduction X X' η η' δ D h D' h' ι ι') :
    IsMatReduction X' X η' η (-δ) D' h' D h ι' ι where
  comm_hom := R.comm_inv
  comm_inv := R.comm_hom
  hom_inv := R.inv_hom
  inv_hom := R.hom_inv
  shift_hom := R.shift_inv
  shift_inv := (neg_neg δ).symm ▸ R.shift_hom
  deg_hom := R.deg_inv
  deg_inv := (neg_neg δ).symm ▸ R.deg_hom

variable [DecidableEq S] [DecidableEq S']

/-- **A reduction is carried along renamings of the summands.**  Let the smoothings `X s` and
`X' t` be isomorphic to smoothings `Y s` and `Y' t`, by isomorphisms of `Cob3l k` that are
homogeneous of degree `0` and commute with the entries of the matrices `D`, `h`, `D'`, `h'`,
`ι`, `ι'` and `D₁`, `h₁`, `D₁'`, `h₁'`, `ι₁`, `ι₁'`.  If the second family of matrices is a
reduction, so is the first. -/
theorem IsMatReduction.transfer (R : IsMatReduction Y Y' η η' δ D₁ h₁ D₁' h₁' ι₁ ι₁')
    (I : ∀ s, Cob3l.of (X s) ≅ Cob3l.of (Y s)) (I' : ∀ t, Cob3l.of (X' t) ≅ Cob3l.of (Y' t))
    (hI : ∀ s, (I s).hom ∈ Cob3l.homogeneous (X s) (Y s) 0 ∧
      (I s).inv ∈ Cob3l.homogeneous (Y s) (X s) 0)
    (hI' : ∀ t, (I' t).hom ∈ Cob3l.homogeneous (X' t) (Y' t) 0 ∧
      (I' t).inv ∈ Cob3l.homogeneous (Y' t) (X' t) 0)
    (hD : ∀ s t, D s t ≫ (I t).hom = (I s).hom ≫ D₁ s t)
    (hh : ∀ s t, h s t ≫ (I t).hom = (I s).hom ≫ h₁ s t)
    (hD' : ∀ s t, D' s t ≫ (I' t).hom = (I' s).hom ≫ D₁' s t)
    (hh' : ∀ s t, h' s t ≫ (I' t).hom = (I' s).hom ≫ h₁' s t)
    (hι : ∀ s t, ι s t ≫ (I' t).hom = (I s).hom ≫ ι₁ s t)
    (hι' : ∀ t s, ι' t s ≫ (I s).hom = (I' t).hom ≫ ι₁' t s) :
    IsMatReduction X X' η η' δ D h D' h' ι ι' := by
  let u := Mat_.diagIso (C := Cob3l k) I
  let u' := Mat_.diagIso (C := Cob3l k) I'
  have eD : D ≫ u.hom = u.hom ≫ D₁ := Mat_.comp_diag_eq_diag_comp _ _ _ _ hD
  have eh : h ≫ u.hom = u.hom ≫ h₁ := Mat_.comp_diag_eq_diag_comp _ _ _ _ hh
  have eD' : D' ≫ u'.hom = u'.hom ≫ D₁' := Mat_.comp_diag_eq_diag_comp _ _ _ _ hD'
  have eh' : h' ≫ u'.hom = u'.hom ≫ h₁' := Mat_.comp_diag_eq_diag_comp _ _ _ _ hh'
  have eι : ι ≫ u'.hom = u.hom ≫ ι₁ := Mat_.comp_diag_eq_diag_comp _ _ _ _ hι
  have eι' : ι' ≫ u.hom = u'.hom ≫ ι₁' := Mat_.comp_diag_eq_diag_comp _ _ _ _ hι'
  have eΦ : reducedHom D h D' h' ι ≫ u'.hom = u.hom ≫ reducedHom D₁ h₁ D₁' h₁' ι₁ :=
    reducedHom_comp_eq _ _ eD eh eD' eh' eι
  have eΦ' : reducedHom D' h' D h ι' ≫ u.hom = u'.hom ≫ reducedHom D₁' h₁' D₁ h₁ ι₁' :=
    reducedHom_comp_eq _ _ eD' eh' eD eh eι'
  have entΦ : ∀ s t, reducedHom D h D' h' ι s t =
      (I s).hom ≫ reducedHom D₁ h₁ D₁' h₁' ι₁ s t ≫ (I' t).inv := by
    intro s t
    have e : reducedHom D h D' h' ι = (u.hom ≫ reducedHom D₁ h₁ D₁' h₁' ι₁) ≫ u'.inv := by
      rw [← eΦ, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [e]
    change (((Mat_.diag fun s => (I s).hom) ≫ reducedHom D₁ h₁ D₁' h₁' ι₁) ≫
      (Mat_.diag fun t => (I' t).inv)) s t = _
    rw [Mat_.comp_diag_apply, Mat_.diag_comp_apply, Category.assoc]
  have entΦ' : ∀ t s, reducedHom D' h' D h ι' t s =
      (I' t).hom ≫ reducedHom D₁' h₁' D₁ h₁ ι₁' t s ≫ (I s).inv := by
    intro t s
    have e : reducedHom D' h' D h ι' = (u'.hom ≫ reducedHom D₁' h₁' D₁ h₁ ι₁') ≫ u.inv := by
      rw [← eΦ', Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [e]
    change (((Mat_.diag fun t => (I' t).hom) ≫ reducedHom D₁' h₁' D₁ h₁ ι₁') ≫
      (Mat_.diag fun s => (I s).inv)) t s = _
    rw [Mat_.comp_diag_apply, Mat_.diag_comp_apply, Category.assoc]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← cancel_mono u'.hom, Category.assoc, eΦ, ← Category.assoc, eD, Category.assoc,
      R.comm_hom, ← Category.assoc, ← eΦ, Category.assoc, Category.assoc, eD']
  · rw [← cancel_mono u.hom, Category.assoc, eΦ', ← Category.assoc, eD', Category.assoc,
      R.comm_inv, ← Category.assoc, ← eΦ', Category.assoc, Category.assoc, eD]
  · rw [← cancel_mono u.hom, Category.assoc, eΦ', ← Category.assoc, eΦ, Category.assoc,
      R.hom_inv]
    simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.comp_id,
      Category.assoc, eD, eh]
    rw [← Category.assoc D, eD, ← Category.assoc h, eh, Category.assoc, Category.assoc]
  · rw [← cancel_mono u'.hom, Category.assoc, eΦ, ← Category.assoc, eΦ', Category.assoc,
      R.inv_hom]
    simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.comp_id,
      Category.assoc, eD', eh']
    rw [← Category.assoc D', eD', ← Category.assoc h', eh', Category.assoc, Category.assoc]
  · intro s t hst
    rw [entΦ, R.shift_hom s t hst, Limits.zero_comp, Limits.comp_zero]
  · intro t s hts
    rw [entΦ', R.shift_inv t s hts, Limits.zero_comp, Limits.comp_zero]
  · intro s t
    rw [entΦ]
    have h := Cob3l.comp_mem_homogeneous (hI s).1
      (Cob3l.comp_mem_homogeneous (R.deg_hom s t) (hI' t).2)
    rw [add_zero, zero_add] at h
    exact h
  · intro t s
    rw [entΦ']
    have h := Cob3l.comp_mem_homogeneous (hI' t).1
      (Cob3l.comp_mem_homogeneous (R.deg_inv t s) (hI s).2)
    rw [add_zero, zero_add] at h
    exact h

end Reduction

end BarNatan
