/-
Entries of the chain maps that are reduced along a cap and a cup.
-/
import Canon.Lemmas.BarNatan.CircleContraction
import Canon.Lemmas.BarNatan.ReducedMatrix

/-!
# Entries of `(1 - h D) ι (1 - D' h')`

For matrices of morphisms and the homotopies `BarNatan.capCupMat` with two non-zero entries,
the entries of the morphism `BarNatan.reducedHom D h D' h' ι` can be read off: in a row and a
column that the homotopies do not touch the entry is that of `ι`
(`BarNatan.reducedHom_capCupMat_apply_of_ne`); in the rows `circ` and `top` and in the columns
`bot'` and `circ'` one term is added (`BarNatan.sub_capCupMat_comp_apply`,
`BarNatan.comp_sub_capCupMat_apply`).

For the cubes of smoothings and the homotopy `BarNatan.circleHomotopy` of a circle this gives
the entries of the chain maps of the second and of the third Reidemeister move:

* `BarNatan.reducedHom_circleHomotopy_apply_of_ne`: between two vertices that the homotopies of
  the two sides do not touch;
* `BarNatan.reducedHom_circleHomotopy_zero_apply_of_ne`, `…_apply_circ`, `…_apply_top`: the
  rows of `(1 - h D) ι`;
* `BarNatan.reducedHom_zero_circleHomotopy_apply_of_ne`, `…_apply_circ`, `…_apply_bot`: the
  columns of `ι' (1 - D h)`;
* `BarNatan.circleIdent_apply`, `BarNatan.circleIdentInv_apply` and their companions: the
  entries of the identification of the vertices that are not contracted.
-/

open CategoryTheory

namespace BarNatan

universe v u

section General

variable {𝒜 : Type*} [Category 𝒜] [Preadditive 𝒜] {A B : 𝒜}

/-- Without a homotopy on the target, `(1 - h D) ι (1 - D' h')` is `(1 - h D) ι`. -/
theorem reducedHom_zero_right (D h : A ⟶ A) (D' : B ⟶ B) (ι : A ⟶ B) :
    reducedHom D h D' 0 ι = (𝟙 A - h ≫ D) ≫ ι := by
  simp [reducedHom]

/-- Without a homotopy on the source, `(1 - h D) ι (1 - D' h')` is `ι (1 - D' h')`. -/
theorem reducedHom_zero_left (D : A ⟶ A) (D' h' : B ⟶ B) (ι : A ⟶ B) :
    reducedHom D 0 D' h' ι = ι ≫ (𝟙 B - D' ≫ h') := by
  simp [reducedHom]

/-- Without homotopies, `(1 - h D) ι (1 - D' h')` is `ι`. -/
theorem reducedHom_zero_zero (D : A ⟶ A) (D' : B ⟶ B) (ι : A ⟶ B) :
    reducedHom D 0 D' 0 ι = ι := by
  simp [reducedHom]

/-- The morphism `(1 - h D) ι (1 - D' h')` changes its sign with `ι`. -/
theorem reducedHom_neg (D h : A ⟶ A) (D' h' : B ⟶ B) (ι : A ⟶ B) :
    reducedHom D h D' h' (-ι) = -reducedHom D h D' h' ι := by
  unfold reducedHom
  rw [Preadditive.neg_comp, Preadditive.comp_neg]

end General

section Entries

variable {C : Type u} [Category.{v} C] [Preadditive C] {S : Type} [Fintype S] [DecidableEq S]
  {X : S → C} {S' : Type} [Fintype S'] [DecidableEq S'] {Y : S' → C}
  (H : ∀ a b, X a ⟶ X b) (H' : ∀ a b, Y a ⟶ Y b) {bot circ top : S} {bot' circ' top' : S'}
  (D : (⟨S, X⟩ : Mat_ C) ⟶ ⟨S, X⟩) (D' : (⟨S', Y⟩ : Mat_ C) ⟶ ⟨S', Y⟩)

/-- The rows of `(1 - h D) M`, for the homotopy `h` with the two entries cap and cup: the row
`circ` loses the row `bot` of `D M` after the cap, the row `top` loses the row `circ` of `D M`
after the cup, and the other rows are those of `M`. -/
theorem sub_capCupMat_comp_apply (hct : circ ≠ top) {Z : Mat_ C} (M : (⟨S, X⟩ : Mat_ C) ⟶ Z)
    (s : S) (t : Z.ι) :
    ((𝟙 _ - capCupMat H bot circ top ≫ D) ≫ M) s t =
      M s t - if s = circ then H s bot ≫ (D ≫ M) bot t
        else if s = top then H s circ ≫ (D ≫ M) circ t else 0 := by
  rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, Mat_.sub_apply',
    capCupMat_comp_apply H hct]

/-- The columns of `M (1 - D' h')`, for the homotopy `h'` with the two entries cap and cup: the
column `bot'` loses the column `circ'` of `M D'` followed by the cap, the column `circ'` loses
the column `top'` of `M D'` followed by the cup, and the other columns are those of `M`. -/
theorem comp_sub_capCupMat_apply (hbc' : bot' ≠ circ') {Z : Mat_ C}
    (M : Z ⟶ (⟨S', Y⟩ : Mat_ C)) (s : Z.ι) (t : S') :
    (M ≫ (𝟙 _ - D' ≫ capCupMat H' bot' circ' top')) s t =
      M s t - if t = bot' then (M ≫ D') s circ' ≫ H' circ' t
        else if t = circ' then (M ≫ D') s top' ≫ H' top' t else 0 := by
  rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, Mat_.sub_apply',
    comp_capCupMat_apply H' hbc']

/-- **An entry of `(1 - h D) ι (1 - D' h')` away from the homotopies**: in a row other than
`circ` and `top` and a column other than `bot'` and `circ'` it is the entry of `ι`. -/
theorem reducedHom_capCupMat_apply_of_ne (ι : (⟨S, X⟩ : Mat_ C) ⟶ ⟨S', Y⟩) (hct : circ ≠ top)
    (hbc' : bot' ≠ circ') {s : S} {t : S'} (hs : s ≠ circ) (hs' : s ≠ top) (ht : t ≠ bot')
    (ht' : t ≠ circ') :
    reducedHom D (capCupMat H bot circ top) D' (capCupMat H' bot' circ' top') ι s t =
      ι s t := by
  unfold reducedHom
  rw [sub_capCupMat_comp_apply H D hct, if_neg hs, if_neg hs', sub_zero,
    comp_sub_capCupMat_apply H' D' hbc', if_neg ht, if_neg ht', sub_zero]

end Entries

section Circle

variable {k : ℕ} {ι₀ ι₁ : Type} [Fintype ι₀] [DecidableEq ι₀] [Fintype ι₁] [DecidableEq ι₁]
  {X : (ι₀ → Bool) → Smoothing k} {Y : (ι₁ → Bool) → Smoothing k}

/-- The homotopy that contracts a circle is the matrix with the two entries cap and cup. -/
theorem circleHomotopy_eq_capCupMat (X : (ι₀ → Bool) → Smoothing k) (lo : LinearOrder ι₀)
    (bot circ top : ι₀ → Bool) :
    circleHomotopy X lo bot circ top =
      capCupMat (fun s t => cubeSign lo t s • Cob3l.homMk (Cobordism.disks (X s) (X t)))
        bot circ top :=
  rfl

/-- **An entry of the chain map `(1 - h D) ι (1 - D' h')` between two vertices that the
homotopies do not touch**: out of a vertex other than `circ` and `top` and into a vertex other
than `bot'` and `circ'` it is the entry of `ι`. -/
theorem reducedHom_circleHomotopy_apply_of_ne (lo : LinearOrder ι₀) (lo' : LinearOrder ι₁)
    (D : cubeSum X ⟶ cubeSum X) (D' : cubeSum Y ⟶ cubeSum Y) (J : cubeSum X ⟶ cubeSum Y)
    {bot circ top : ι₀ → Bool} {bot' circ' top' : ι₁ → Bool} (hct : circ ≠ top)
    (hbc' : bot' ≠ circ') {s : ι₀ → Bool} {t : ι₁ → Bool} (hs : s ≠ circ) (hs' : s ≠ top)
    (ht : t ≠ bot') (ht' : t ≠ circ') :
    reducedHom D (circleHomotopy X lo bot circ top) D' (circleHomotopy Y lo' bot' circ' top') J
      s t = J s t :=
  reducedHom_capCupMat_apply_of_ne _ _ D D' J hct hbc' hs hs' ht ht'

/-- **The entries of `(1 - h D) ι` out of the vertices that the homotopy does not touch**: out
of a vertex other than `circ` and `top` they are the entries of `ι`. -/
theorem reducedHom_circleHomotopy_zero_apply_of_ne (lo : LinearOrder ι₀)
    (D : cubeSum X ⟶ cubeSum X) (D' : cubeSum Y ⟶ cubeSum Y) (J : cubeSum X ⟶ cubeSum Y)
    {bot circ top : ι₀ → Bool} (hct : circ ≠ top) {s : ι₀ → Bool} (hs : s ≠ circ)
    (hs' : s ≠ top) (t : ι₁ → Bool) :
    reducedHom D (circleHomotopy X lo bot circ top) D' 0 J s t = J s t := by
  rw [reducedHom_zero_right, circleHomotopy_eq_capCupMat, sub_capCupMat_comp_apply _ D hct,
    if_neg hs, if_neg hs', sub_zero]

/-- **The entries of `(1 - h D) ι` out of the vertex with the circle**: the entry of `ι`, minus
the cap of the circle followed by the row `bot` of `D ι`. -/
theorem reducedHom_circleHomotopy_zero_apply_circ (lo : LinearOrder ι₀)
    (D : cubeSum X ⟶ cubeSum X) (D' : cubeSum Y ⟶ cubeSum Y) (J : cubeSum X ⟶ cubeSum Y)
    {bot circ top : ι₀ → Bool} (hct : circ ≠ top) (t : ι₁ → Bool) :
    reducedHom D (circleHomotopy X lo bot circ top) D' 0 J circ t =
      J circ t - (cubeSign lo bot circ • Cob3l.homMk (Cobordism.disks (X circ) (X bot))) ≫
        (D ≫ J) bot t := by
  rw [reducedHom_zero_right, circleHomotopy_eq_capCupMat, sub_capCupMat_comp_apply _ D hct,
    if_pos rfl]

/-- **The entries of `(1 - h D) ι` out of the vertex `top`**: the entry of `ι`, minus the cup
of the circle followed by the row `circ` of `D ι`. -/
theorem reducedHom_circleHomotopy_zero_apply_top (lo : LinearOrder ι₀)
    (D : cubeSum X ⟶ cubeSum X) (D' : cubeSum Y ⟶ cubeSum Y) (J : cubeSum X ⟶ cubeSum Y)
    {bot circ top : ι₀ → Bool} (hct : circ ≠ top) (t : ι₁ → Bool) :
    reducedHom D (circleHomotopy X lo bot circ top) D' 0 J top t =
      J top t - (cubeSign lo circ top • Cob3l.homMk (Cobordism.disks (X top) (X circ))) ≫
        (D ≫ J) circ t := by
  rw [reducedHom_zero_right, circleHomotopy_eq_capCupMat, sub_capCupMat_comp_apply _ D hct,
    if_neg (Ne.symm hct), if_pos rfl]

/-- **The entries of `ι' (1 - D h)` into the vertices that the homotopy does not touch**: into
a vertex other than `bot` and `circ` they are the entries of `ι'`. -/
theorem reducedHom_zero_circleHomotopy_apply_of_ne (lo : LinearOrder ι₀)
    (D : cubeSum X ⟶ cubeSum X) (D' : cubeSum Y ⟶ cubeSum Y) (J : cubeSum Y ⟶ cubeSum X)
    {bot circ top : ι₀ → Bool} (hbc : bot ≠ circ) (t : ι₁ → Bool) {s : ι₀ → Bool}
    (hs : s ≠ bot) (hs' : s ≠ circ) :
    reducedHom D' 0 D (circleHomotopy X lo bot circ top) J t s = J t s := by
  rw [reducedHom_zero_left, circleHomotopy_eq_capCupMat, comp_sub_capCupMat_apply _ D hbc,
    if_neg hs, if_neg hs', sub_zero]

/-- **The entries of `ι' (1 - D h)` into the vertex with the circle**: the entry of `ι'`, minus
the column `top` of `ι' D` followed by the cup of the circle. -/
theorem reducedHom_zero_circleHomotopy_apply_circ (lo : LinearOrder ι₀)
    (D : cubeSum X ⟶ cubeSum X) (D' : cubeSum Y ⟶ cubeSum Y) (J : cubeSum Y ⟶ cubeSum X)
    {bot circ top : ι₀ → Bool} (hbc : bot ≠ circ) (t : ι₁ → Bool) :
    reducedHom D' 0 D (circleHomotopy X lo bot circ top) J t circ =
      J t circ - (J ≫ D) t top ≫
        (cubeSign lo circ top • Cob3l.homMk (Cobordism.disks (X top) (X circ))) := by
  rw [reducedHom_zero_left, circleHomotopy_eq_capCupMat, comp_sub_capCupMat_apply _ D hbc,
    if_neg (Ne.symm hbc), if_pos rfl]

/-- **The entries of `ι' (1 - D h)` into the vertex `bot`**: the entry of `ι'`, minus the
column `circ` of `ι' D` followed by the cap of the circle. -/
theorem reducedHom_zero_circleHomotopy_apply_bot (lo : LinearOrder ι₀)
    (D : cubeSum X ⟶ cubeSum X) (D' : cubeSum Y ⟶ cubeSum Y) (J : cubeSum Y ⟶ cubeSum X)
    {bot circ top : ι₀ → Bool} (hbc : bot ≠ circ) (t : ι₁ → Bool) :
    reducedHom D' 0 D (circleHomotopy X lo bot circ top) J t bot =
      J t bot - (J ≫ D) t circ ≫
        (cubeSign lo bot circ • Cob3l.homMk (Cobordism.disks (X circ) (X bot))) := by
  rw [reducedHom_zero_left, circleHomotopy_eq_capCupMat, comp_sub_capCupMat_apply _ D hbc,
    if_pos rfl]

/-- The identification of the vertices that are not contracted, at such a vertex `a` and the
vertex `τ a`: the disks with the sign `ε a`. -/
theorem circleIdent_apply {bot circ top : ι₀ → Bool} (τ : (ι₀ → Bool) → ι₁ → Bool)
    (ε : (ι₀ → Bool) → ℤ) {a : ι₀ → Bool} {b : ι₁ → Bool}
    (ha : ¬ (a = bot ∨ a = circ ∨ a = top)) (hb : b = τ a) :
    circleIdent X Y bot circ top τ ε a b = ε a • Cob3l.homMk (Cobordism.disks (X a) (Y b)) :=
  if_pos ⟨ha, hb⟩

/-- The identification of the vertices that are not contracted has no entry out of a
contracted vertex. -/
theorem circleIdent_apply_of_contracted {bot circ top : ι₀ → Bool}
    (τ : (ι₀ → Bool) → ι₁ → Bool) (ε : (ι₀ → Bool) → ℤ) {a : ι₀ → Bool} (b : ι₁ → Bool)
    (ha : a = bot ∨ a = circ ∨ a = top) : circleIdent X Y bot circ top τ ε a b = 0 :=
  if_neg fun h => h.1 ha

/-- The identification of the vertices that are not contracted has no entry from `a` to a
vertex other than `τ a`. -/
theorem circleIdent_apply_of_ne {bot circ top : ι₀ → Bool} (τ : (ι₀ → Bool) → ι₁ → Bool)
    (ε : (ι₀ → Bool) → ℤ) (a : ι₀ → Bool) {b : ι₁ → Bool} (hb : b ≠ τ a) :
    circleIdent X Y bot circ top τ ε a b = 0 :=
  if_neg fun h => hb h.2

/-- The identification read backwards, at the vertex `τ a` and a vertex `a` that is not
contracted: the disks with the sign `ε a`. -/
theorem circleIdentInv_apply {bot circ top : ι₀ → Bool} (τ : (ι₀ → Bool) → ι₁ → Bool)
    (ε : (ι₀ → Bool) → ℤ) {a : ι₀ → Bool} {b : ι₁ → Bool}
    (ha : ¬ (a = bot ∨ a = circ ∨ a = top)) (hb : b = τ a) :
    circleIdentInv X Y bot circ top τ ε b a = ε a • Cob3l.homMk (Cobordism.disks (Y b) (X a)) :=
  if_pos ⟨ha, hb⟩

/-- The identification read backwards has no entry into a contracted vertex. -/
theorem circleIdentInv_apply_of_contracted {bot circ top : ι₀ → Bool}
    (τ : (ι₀ → Bool) → ι₁ → Bool) (ε : (ι₀ → Bool) → ℤ) {a : ι₀ → Bool} (b : ι₁ → Bool)
    (ha : a = bot ∨ a = circ ∨ a = top) : circleIdentInv X Y bot circ top τ ε b a = 0 :=
  if_neg fun h => h.1 ha

/-- The identification read backwards has no entry into `a` from a vertex other than `τ a`. -/
theorem circleIdentInv_apply_of_ne {bot circ top : ι₀ → Bool} (τ : (ι₀ → Bool) → ι₁ → Bool)
    (ε : (ι₀ → Bool) → ℤ) (a : ι₀ → Bool) {b : ι₁ → Bool} (hb : b ≠ τ a) :
    circleIdentInv X Y bot circ top τ ε b a = 0 :=
  if_neg fun h => hb h.2

end Circle

end BarNatan
