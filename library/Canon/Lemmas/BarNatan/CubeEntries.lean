/-
The entries of a homotopy equivalence between the formal complexes of two cubes.
-/
import Canon.Lemmas.BarNatan.CubeHom
import Canon.Lemmas.BarNatan.CubeOperation

/-!
# Reading a homotopy equivalence of cube complexes off its entries

The chain objects of the formal complex of a cube are formal direct sums over the vertices of a
layer, so that every morphism between such chain objects is the matrix of a family of entries
between vertices (`BarNatan.exists_cubeMatrix_eq`).  Hence a homotopy equivalence between the
formal complexes of two commutative cubes consists of four families of entries, those of the
two chain maps and of the two homotopies, subject to identities between vertices
(`BarNatan.CubeEquivData`, `BarNatan.nonempty_cubeEquivData`).  These identities do not mention
the listings of the layers, they are carried along by additive functors
(`BarNatan.CubeEquivData.map`), and they give back homotopies between the chain maps with these
entries, for all listings of the layers (`BarNatan.CubeEquivData.nonempty_homotopy`).
-/

open CategoryTheory

namespace BarNatan

universe v u

variable {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {C : Type u} [Category.{v} C] [Preadditive C]

section Entries

variable {X : (ι → Bool) → C} {Y : (ι' → Bool) → C}

open Classical in
/-- The entry between two vertices of a morphism between chain objects of the formal complexes
of two cubes; it is zero unless the two vertices belong to the layers concerned. -/
noncomputable def cubeEntryOf (so : LinearOrder (ι → Bool)) (shift j : ℤ)
    (so' : LinearOrder (ι' → Bool)) (shift' j' : ℤ)
    (φ : cubeObj X so shift j ⟶ cubeObj Y so' shift' j') (s : ι → Bool) (t : ι' → Bool) :
    X s ⟶ Y t :=
  ∑ a : Fin (cubeLayer ι shift j).card, ∑ b : Fin (cubeLayer ι' shift' j').card,
    if h : cubeVertex so shift j a = s ∧ cubeVertex so' shift' j' b = t then
      eqToHom (congrArg X h.1.symm) ≫ φ a b ≫ eqToHom (congrArg Y h.2)
    else 0

/-- A morphism between chain objects of the formal complexes of two cubes is the matrix of its
entries. -/
theorem cubeMatrix_cubeEntryOf (so : LinearOrder (ι → Bool)) (shift j : ℤ)
    (so' : LinearOrder (ι' → Bool)) (shift' j' : ℤ)
    (φ : cubeObj X so shift j ⟶ cubeObj Y so' shift' j') :
    cubeMatrix (cubeEntryOf so shift j so' shift' j' φ) so shift j so' shift' j' = φ := by
  ext a₀ b₀
  change cubeEntryOf so shift j so' shift' j' φ (cubeVertex so shift j a₀)
    (cubeVertex so' shift' j' b₀) = φ a₀ b₀
  unfold cubeEntryOf
  rw [Finset.sum_eq_single a₀ (fun a _ ha => Finset.sum_eq_zero fun b _ =>
      dif_neg fun h => ha (cubeVertex_injective so shift j h.1))
      (fun h => (h (Finset.mem_univ _)).elim),
    Finset.sum_eq_single b₀ (fun b _ hb =>
      dif_neg fun h => hb (cubeVertex_injective so' shift' j' h.2))
      (fun h => (h (Finset.mem_univ _)).elim),
    dif_pos ⟨rfl, rfl⟩, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- **Every family of morphisms between the chain objects of the formal complexes of two cubes
is given by one family of entries between vertices**, the degree of the target being a function
`g` of the degree of the source. -/
theorem exists_cubeMatrix_eq (so : LinearOrder (ι → Bool)) (shift : ℤ)
    (so' : LinearOrder (ι' → Bool)) (shift' : ℤ) (g : ℤ → ℤ)
    (φ : ∀ j, cubeObj X so shift j ⟶ cubeObj Y so' shift' (g j)) :
    ∃ m : ∀ s t, X s ⟶ Y t, ∀ j, φ j = cubeMatrix m so shift j so' shift' (g j) := by
  refine ⟨fun s t => cubeEntryOf so shift ((cubeHeight s : ℤ) - shift) so' shift'
    (g ((cubeHeight s : ℤ) - shift)) (φ ((cubeHeight s : ℤ) - shift)) s t, fun j => ?_⟩
  refine (cubeMatrix_cubeEntryOf so shift j so' shift' (g j) (φ j)).symm.trans
    (cubeMatrix_congr fun s hs t _ => ?_)
  obtain rfl : j = (cubeHeight s : ℤ) - shift := by
    rw [mem_cubeLayer_iff] at hs
    omega
  rfl

/-- Two matrices given by their entries between vertices are equal only if the entries between
the vertices of the two layers concerned are equal. -/
theorem eq_of_cubeMatrix_eq {m m' : ∀ s t, X s ⟶ Y t} {so : LinearOrder (ι → Bool)}
    {shift j : ℤ} {so' : LinearOrder (ι' → Bool)} {shift' j' : ℤ}
    (h : cubeMatrix m so shift j so' shift' j' = cubeMatrix m' so shift j so' shift' j')
    {s : ι → Bool} (hs : s ∈ cubeLayer ι shift j) {t : ι' → Bool}
    (ht : t ∈ cubeLayer ι' shift' j') : m s t = m' s t := by
  obtain ⟨a, rfl⟩ := exists_cubeVertex_eq so shift j s hs
  obtain ⟨b, rfl⟩ := exists_cubeVertex_eq so' shift' j' t ht
  exact congrFun (congrFun h a) b

end Entries

end BarNatan

namespace BarNatan

universe v u

variable {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {C : Type u} [Category.{v} C] [Preadditive C]

/-- **The entries of a homotopy equivalence** between the formal complexes of two cubes with
edge maps `e` and `e'`: entries `hom` and `inv` of two chain maps, which commute with the
signed edge maps, and entries `k` and `k'` of two homotopies, such that `hom` followed by
`inv` is the identity matrix up to the homotopy `k`, and `inv` followed by `hom` is the
identity matrix up to the homotopy `k'`. -/
structure CubeEquivData {X : (ι → Bool) → C} {Y : (ι' → Bool) → C} (e : ∀ s s', X s ⟶ X s')
    (lo : LinearOrder ι) (shift : ℤ) (e' : ∀ t t', Y t ⟶ Y t') (lo' : LinearOrder ι')
    (shift' : ℤ) where
  /-- The entries of the chain map from the first complex to the second. -/
  hom : ∀ s t, X s ⟶ Y t
  /-- The entries of the chain map from the second complex to the first. -/
  inv : ∀ t s, Y t ⟶ X s
  /-- The entries of the homotopy on the first complex. -/
  k : ∀ s s', X s ⟶ X s'
  /-- The entries of the homotopy on the second complex. -/
  k' : ∀ t t', Y t ⟶ Y t'
  hom_comm : ∀ j : ℤ, ∀ s ∈ cubeLayer ι shift j, ∀ t ∈ cubeLayer ι' shift' (j + 1),
    ∑ t', hom s t' ≫ cubeEdge e' lo' t' t = ∑ s', cubeEdge e lo s s' ≫ hom s' t
  inv_comm : ∀ j : ℤ, ∀ t ∈ cubeLayer ι' shift' j, ∀ s ∈ cubeLayer ι shift (j + 1),
    ∑ s', inv t s' ≫ cubeEdge e lo s' s = ∑ t', cubeEdge e' lo' t t' ≫ inv t' s
  hom_inv : ∀ j : ℤ, ∀ s ∈ cubeLayer ι shift j, ∀ u ∈ cubeLayer ι shift j,
    ∑ t ∈ cubeLayer ι' shift' j, hom s t ≫ inv t u =
      ∑ s', cubeEdge e lo s s' ≫ k s' u + ∑ u', k s u' ≫ cubeEdge e lo u' u + cubeDelta X s u
  inv_hom : ∀ j : ℤ, ∀ t ∈ cubeLayer ι' shift' j, ∀ v ∈ cubeLayer ι' shift' j,
    ∑ s ∈ cubeLayer ι shift j, inv t s ≫ hom s v =
      ∑ t', cubeEdge e' lo' t t' ≫ k' t' v + ∑ v', k' t v' ≫ cubeEdge e' lo' v' v +
        cubeDelta Y t v

section Read

variable {X : (ι → Bool) → C} {Y : (ι' → Bool) → C} {e : ∀ s s', X s ⟶ X s'}
  {e' : ∀ t t', Y t ⟶ Y t'}

/-- The entries of a chain map between the formal complexes of two commutative cubes commute
with the signed edge maps. -/
theorem comm_of_cubeMatrix_eq {he : IsCommCube e} {he' : IsCommCube e'} {lo : LinearOrder ι}
    {so : LinearOrder (ι → Bool)} {shift : ℤ} {lo' : LinearOrder ι'}
    {so' : LinearOrder (ι' → Bool)} {shift' : ℤ}
    (φ : cubeComplex e he lo so shift ⟶ cubeComplex e' he' lo' so' shift')
    (m : ∀ s t, X s ⟶ Y t) (hφ : ∀ j, φ.f j = cubeMatrix m so shift j so' shift' j) (j : ℤ)
    {s : ι → Bool} (hs : s ∈ cubeLayer ι shift j) {t : ι' → Bool}
    (ht : t ∈ cubeLayer ι' shift' (j + 1)) :
    ∑ t', m s t' ≫ cubeEdge e' lo' t' t = ∑ s', cubeEdge e lo s s' ≫ m s' t := by
  have h := φ.comm j (j + 1)
  have h3 : cubeMatrix (fun s t => ∑ t' ∈ cubeLayer ι' shift' j, m s t' ≫ cubeEdge e' lo' t' t)
      so shift j so' shift' (j + 1) =
      cubeMatrix (fun s t => ∑ s' ∈ cubeLayer ι shift (j + 1), cubeEdge e lo s s' ≫ m s' t)
        so shift j so' shift' (j + 1) :=
    (cubeMatrix_comp m (cubeEdge e' lo') so shift j so' shift' j so' shift' (j + 1)).symm.trans
      (((congrArg₂ (fun (a : cubeObj X so shift j ⟶ cubeObj Y so' shift' j)
          (b : cubeObj Y so' shift' j ⟶ cubeObj Y so' shift' (j + 1)) => a ≫ b) (hφ j)
          (cubeComplex_d_eq_cubeMatrix e' he' lo' so' shift' (rfl : j + 1 = j + 1))).symm.trans
        h).trans
      ((congrArg₂ (fun (a : cubeObj X so shift j ⟶ cubeObj X so shift (j + 1))
          (b : cubeObj X so shift (j + 1) ⟶ cubeObj Y so' shift' (j + 1)) => a ≫ b)
          (cubeComplex_d_eq_cubeMatrix e he lo so shift (rfl : j + 1 = j + 1))
          (hφ (j + 1))).trans
        (cubeMatrix_comp (cubeEdge e lo) m so shift j so shift (j + 1) so' shift' (j + 1))))
  have h' := eq_of_cubeMatrix_eq h3 hs ht
  rw [sum_cubeLayer_comp_cubeEdge e' lo' ht (fun t' => m s t'),
    sum_cubeLayer_cubeEdge_comp e lo hs (fun s' => m s' t)] at h'
  exact h'

/-- The entries of two chain maps between the formal complexes of two commutative cubes and of
a homotopy between them: in every degree, the entries of the first chain map are those of the
second one plus the entries of the homotopy composed with the signed edge maps on either
side. -/
theorem entry_eq_of_homotopy {he : IsCommCube e} {he' : IsCommCube e'} {lo : LinearOrder ι}
    {so : LinearOrder (ι → Bool)} {shift : ℤ} {lo' : LinearOrder ι'}
    {so' : LinearOrder (ι' → Bool)} {shift' : ℤ}
    {φ ψ : cubeComplex e he lo so shift ⟶ cubeComplex e' he' lo' so' shift'}
    (H : Homotopy φ ψ) (m m' k : ∀ s t, X s ⟶ Y t) (j : ℤ)
    (hφ : φ.f j = cubeMatrix m so shift j so' shift' j)
    (hψ : ψ.f j = cubeMatrix m' so shift j so' shift' j)
    (hk : ∀ i, H.hom i (i - 1) = cubeMatrix k so shift i so' shift' (i - 1))
    {s : ι → Bool} (hs : s ∈ cubeLayer ι shift j) {t : ι' → Bool}
    (ht : t ∈ cubeLayer ι' shift' j) :
    m s t = ∑ s', cubeEdge e lo s s' ≫ k s' t + ∑ t', k s t' ≫ cubeEdge e' lo' t' t +
      m' s t := by
  have h1 : (ComplexShape.up ℤ).Rel j (j + 1) := rfl
  have h2 : (ComplexShape.up ℤ).Rel (j - 1) j := by simp
  have hk' : H.hom (j + 1) j = cubeMatrix k so shift (j + 1) so' shift' j := by
    have h3 := hk (j + 1)
    rwa [add_sub_cancel_right] at h3
  have hd1 : (cubeComplex e he lo so shift).d j (j + 1) ≫ H.hom (j + 1) j =
      cubeMatrix (fun s t => ∑ s' ∈ cubeLayer ι shift (j + 1), cubeEdge e lo s s' ≫ k s' t)
        so shift j so' shift' j :=
    ((congrArg (· ≫ H.hom (j + 1) j)
        (cubeComplex_d_eq_cubeMatrix e he lo so shift (rfl : j + 1 = j + 1))).trans
      (congrArg (cubeMatrix (cubeEdge e lo) so shift j so shift (j + 1) ≫ ·) hk')).trans
      (cubeMatrix_comp (cubeEdge e lo) k so shift j so shift (j + 1) so' shift' j)
  have hd2 : H.hom j (j - 1) ≫ (cubeComplex e' he' lo' so' shift').d (j - 1) j =
      cubeMatrix (fun s t => ∑ t' ∈ cubeLayer ι' shift' (j - 1), k s t' ≫ cubeEdge e' lo' t' t)
        so shift j so' shift' j :=
    ((congrArg (H.hom j (j - 1) ≫ ·)
        (cubeComplex_d_eq_cubeMatrix e' he' lo' so' shift' (sub_add_cancel j 1))).trans
      (congrArg (· ≫ cubeMatrix (cubeEdge e' lo') so' shift' (j - 1) so' shift' j) (hk j))).trans
      (cubeMatrix_comp k (cubeEdge e' lo') so shift j so' shift' (j - 1) so' shift' j)
  have h := H.comm j
  rw [dNext_eq _ h1, prevD_eq _ h2] at h
  have h3 : cubeMatrix m so shift j so' shift' j = cubeMatrix (fun s t =>
      ∑ s' ∈ cubeLayer ι shift (j + 1), cubeEdge e lo s s' ≫ k s' t +
        ∑ t' ∈ cubeLayer ι' shift' (j - 1), k s t' ≫ cubeEdge e' lo' t' t + m' s t)
      so shift j so' shift' j :=
    hφ.symm.trans (h.trans
      (congrArg₂ (fun a b : cubeObj X so shift j ⟶ cubeObj Y so' shift' j => a + b)
        (congrArg₂ (fun a b : cubeObj X so shift j ⟶ cubeObj Y so' shift' j => a + b) hd1 hd2)
        hψ))
  have h' := eq_of_cubeMatrix_eq h3 hs ht
  have ht' : t ∈ cubeLayer ι' shift' (j - 1 + 1) := by rwa [sub_add_cancel]
  rw [sum_cubeLayer_cubeEdge_comp e lo hs (fun s' => k s' t),
    sum_cubeLayer_comp_cubeEdge e' lo' ht' (fun t' => k s t')] at h'
  exact h'

/-- **A homotopy equivalence between the formal complexes of two commutative cubes is given by
entries**: those of its two chain maps and of its two homotopies. -/
theorem nonempty_cubeEquivData {he : IsCommCube e} {he' : IsCommCube e'} {lo : LinearOrder ι}
    {so : LinearOrder (ι → Bool)} {shift : ℤ} {lo' : LinearOrder ι'}
    {so' : LinearOrder (ι' → Bool)} {shift' : ℤ}
    (E : HomotopyEquiv (cubeComplex e he lo so shift) (cubeComplex e' he' lo' so' shift')) :
    Nonempty (CubeEquivData e lo shift e' lo' shift') := by
  obtain ⟨m, hm⟩ := exists_cubeMatrix_eq so shift so' shift' (fun j => j) fun j => E.hom.f j
  obtain ⟨m', hm'⟩ := exists_cubeMatrix_eq so' shift' so shift (fun j => j) fun j => E.inv.f j
  obtain ⟨k, hk⟩ := exists_cubeMatrix_eq so shift so shift (fun j => j - 1)
    fun j => E.homotopyHomInvId.hom j (j - 1)
  obtain ⟨k', hk'⟩ := exists_cubeMatrix_eq so' shift' so' shift' (fun j => j - 1)
    fun j => E.homotopyInvHomId.hom j (j - 1)
  refine ⟨⟨m, m', k, k', fun j s hs t ht => comm_of_cubeMatrix_eq E.hom m hm j hs ht,
    fun j t ht s hs => comm_of_cubeMatrix_eq E.inv m' hm' j ht hs, fun j s hs u hu => ?_,
    fun j t ht v hv => ?_⟩⟩
  · exact entry_eq_of_homotopy E.homotopyHomInvId
      (fun s u => ∑ t ∈ cubeLayer ι' shift' j, m s t ≫ m' t u) (cubeDelta X) k j
      ((congrArg₂ (fun (a : cubeObj X so shift j ⟶ cubeObj Y so' shift' j)
          (b : cubeObj Y so' shift' j ⟶ cubeObj X so shift j) => a ≫ b) (hm j) (hm' j)).trans
        (cubeMatrix_comp m m' so shift j so' shift' j so shift j))
      (cubeMatrix_cubeDelta X so shift j).symm hk hs hu
  · exact entry_eq_of_homotopy E.homotopyInvHomId
      (fun t v => ∑ s ∈ cubeLayer ι shift j, m' t s ≫ m s v) (cubeDelta Y) k' j
      ((congrArg₂ (fun (a : cubeObj Y so' shift' j ⟶ cubeObj X so shift j)
          (b : cubeObj X so shift j ⟶ cubeObj Y so' shift' j) => a ≫ b) (hm' j) (hm j)).trans
        (cubeMatrix_comp m' m so' shift' j so shift j so' shift' j))
      (cubeMatrix_cubeDelta Y so' shift' j).symm hk' ht hv

end Read

section Transport

variable {X : (ι → Bool) → C} {Y : (ι' → Bool) → C} {e : ∀ s s', X s ⟶ X s'}
  {e' : ∀ t t', Y t ⟶ Y t'} {lo : LinearOrder ι} {shift : ℤ} {lo' : LinearOrder ι'}
  {shift' : ℤ}

/-- The entries of a homotopy equivalence, read backwards. -/
def CubeEquivData.symm (D : CubeEquivData e lo shift e' lo' shift') :
    CubeEquivData e' lo' shift' e lo shift where
  hom := D.inv
  inv := D.hom
  k := D.k'
  k' := D.k
  hom_comm := D.inv_comm
  inv_comm := D.hom_comm
  hom_inv := D.inv_hom
  inv_hom := D.hom_inv

omit [DecidableEq ι] in
/-- The signed edge maps of a cube depend on its maps along the edges only. -/
theorem cubeEdge_congr {e₁ e₂ : ∀ s s', X s ⟶ X s'}
    (h : ∀ s s', IsCubeEdge s s' → e₁ s s' = e₂ s s') (lo : LinearOrder ι) :
    cubeEdge e₁ lo = cubeEdge e₂ lo := by
  funext s s'
  by_cases hE : IsCubeEdge s s'
  · rw [cubeEdge_eq e₁ lo hE, cubeEdge_eq e₂ lo hE, h s s' hE]
  · rw [cubeEdge_eq_zero e₁ lo hE, cubeEdge_eq_zero e₂ lo hE]

/-- The entries of a homotopy equivalence between the formal complexes of two cubes are such
entries for any two cubes with the same maps along the edges. -/
def CubeEquivData.congr (D : CubeEquivData e lo shift e' lo' shift')
    {e₂ : ∀ s s', X s ⟶ X s'} {e₂' : ∀ t t', Y t ⟶ Y t'}
    (h : ∀ s s', IsCubeEdge s s' → e s s' = e₂ s s')
    (h' : ∀ t t', IsCubeEdge t t' → e' t t' = e₂' t t') :
    CubeEquivData e₂ lo shift e₂' lo' shift' where
  hom := D.hom
  inv := D.inv
  k := D.k
  k' := D.k'
  hom_comm := cubeEdge_congr h lo ▸ cubeEdge_congr h' lo' ▸ D.hom_comm
  inv_comm := cubeEdge_congr h lo ▸ cubeEdge_congr h' lo' ▸ D.inv_comm
  hom_inv := cubeEdge_congr h lo ▸ D.hom_inv
  inv_hom := cubeEdge_congr h' lo' ▸ D.inv_hom

variable {C' : Type u} [Category.{v} C'] [Preadditive C']

/-- An additive functor carries the entries of a homotopy equivalence between the formal
complexes of two cubes to such entries for the images of the cubes. -/
def CubeEquivData.map (D : CubeEquivData e lo shift e' lo' shift') (G : C ⥤ C') [G.Additive] :
    CubeEquivData (X := fun s => G.obj (X s)) (Y := fun t => G.obj (Y t))
      (fun s s' => G.map (e s s')) lo shift (fun t t' => G.map (e' t t')) lo' shift' where
  hom s t := G.map (D.hom s t)
  inv t s := G.map (D.inv t s)
  k s s' := G.map (D.k s s')
  k' t t' := G.map (D.k' t t')
  hom_comm j s hs t ht := by
    have h := congrArg G.map (D.hom_comm j s hs t ht)
    rw [G.map_sum, G.map_sum] at h
    refine Eq.trans (Finset.sum_congr rfl fun t' _ => ?_)
      (h.trans (Finset.sum_congr rfl fun s' _ => ?_))
    · rw [G.map_comp, map_cubeEdge]
    · rw [G.map_comp, map_cubeEdge]
  inv_comm j t ht s hs := by
    have h := congrArg G.map (D.inv_comm j t ht s hs)
    rw [G.map_sum, G.map_sum] at h
    refine Eq.trans (Finset.sum_congr rfl fun s' _ => ?_)
      (h.trans (Finset.sum_congr rfl fun t' _ => ?_))
    · rw [G.map_comp, map_cubeEdge]
    · rw [G.map_comp, map_cubeEdge]
  hom_inv j s hs u hu := by
    have h := congrArg G.map (D.hom_inv j s hs u hu)
    rw [G.map_sum, G.map_add, G.map_add, G.map_sum, G.map_sum] at h
    refine Eq.trans (Finset.sum_congr rfl fun t _ => (G.map_comp _ _).symm) (h.trans ?_)
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (Finset.sum_congr rfl fun s' _ => ?_)
      (Finset.sum_congr rfl fun u' _ => ?_)) (map_cubeDelta X G s u)
    · rw [G.map_comp, map_cubeEdge]
    · rw [G.map_comp, map_cubeEdge]
  inv_hom j t ht v hv := by
    have h := congrArg G.map (D.inv_hom j t ht v hv)
    rw [G.map_sum, G.map_add, G.map_add, G.map_sum, G.map_sum] at h
    refine Eq.trans (Finset.sum_congr rfl fun s _ => (G.map_comp _ _).symm) (h.trans ?_)
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (Finset.sum_congr rfl fun t' _ => ?_)
      (Finset.sum_congr rfl fun v' _ => ?_)) (map_cubeDelta Y G t v)
    · rw [G.map_comp, map_cubeEdge]
    · rw [G.map_comp, map_cubeEdge]

end Transport

section Homotopy

variable {X : (ι → Bool) → C} {Y : (ι' → Bool) → C} {e : ∀ s s', X s ⟶ X s'}
  {e' : ∀ t t', Y t ⟶ Y t'} {lo : LinearOrder ι} {shift : ℤ} {lo' : LinearOrder ι'}
  {shift' : ℤ}

/-- **Entries of a homotopy equivalence give a homotopy equivalence.**  The chain map with the
entries `hom`, followed by the chain map with the entries `inv`, is homotopic to the identity,
for all listings of the layers. -/
theorem CubeEquivData.nonempty_homotopy (D : CubeEquivData e lo shift e' lo' shift')
    (he : IsCommCube e) (he' : IsCommCube e') (so : LinearOrder (ι → Bool))
    (so' : LinearOrder (ι' → Bool)) :
    Nonempty (Homotopy
      (cubeComplexHom he he' lo so shift lo' so' shift' D.hom D.hom_comm ≫
        cubeComplexHom he' he lo' so' shift' lo so shift D.inv D.inv_comm) (𝟙 _)) := by
  have key : ∀ (j : ℤ) (s : ι → Bool), s ∈ cubeLayer ι shift j →
      (cubeHeight s : ℤ) - shift = j := fun j s hs => by
    rw [(mem_cubeLayer_iff s shift j).1 hs, add_sub_cancel_right]
  refine ⟨cubeHomotopy
    (fun s u => ∑ t ∈ cubeLayer ι' shift' ((cubeHeight s : ℤ) - shift), D.hom s t ≫ D.inv t u)
    (cubeDelta X) D.k (fun j => ?_) (fun j => (cubeMatrix_cubeDelta X so shift j).symm)
    fun j s hs u hu => ?_⟩
  · refine (cubeMatrix_comp D.hom D.inv so shift j so' shift' j so shift j).trans
      (cubeMatrix_congr fun s hs u _ => ?_)
    rw [key j s hs]
  · change ∑ t ∈ cubeLayer ι' shift' ((cubeHeight s : ℤ) - shift), D.hom s t ≫ D.inv t u = _
    rw [key j s hs]
    exact D.hom_inv j s hs u hu

end Homotopy

end BarNatan
