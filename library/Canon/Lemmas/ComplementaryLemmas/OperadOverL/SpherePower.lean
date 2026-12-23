import Canon.Lemmas.ComplementaryLemmas.OperadOverL.LevelPoint
import Canon.Lemmas.ComplementaryLemmas.OperadOverL.SphereModule

/-!
# Products of several points of the sphere spectrum

Let `Z` be a spectrum over `E` and `iⱼ : U → E` linear isometries with orthogonal images. A point of
`Z` is multiplied by points `xⱼ` of the sphere spectrum over `U`, one after the other.

## Main definitions

* `ComplementaryLemmas.Sphere.power`: the product `p x₁ ⋯ xₙ`.

## Main statements

* `ComplementaryLemmas.Sphere.power_shift`: `(p + b) (x₁ + a₁) ⋯ = p x₁ ⋯ + (b + i₁ a₁ + ⋯)`.
* `ComplementaryLemmas.Sphere.exists_continuous_power`: the product is continuous along compact Hausdorff
  spaces.
-/

universe u

open CoordinateFree
open ComplementaryLemmas.LevelPoint (IsShift)
open FoundationalLemmas.SphereLSpectrum (allLevels)

noncomputable section

namespace ComplementaryLemmas.Sphere

variable {U E : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {Z Z' : Spectrum.{u, u} (allLevels E)}

open Classical in
/-- The product of a point `p` of `Z` and a point `x` of the sphere spectrum, and `p` if the level
of `p` is not orthogonal to the image of `i`. -/
def act (i : U →ₗᵢ[ℝ] E) (p : LevelPoint Z.obj) (x : LevelPoint (sphere U).obj) :
    LevelPoint Z.obj :=
  if h : ∀ a, i a ∈ p.1.1ᗮ then ⟨addLevel p.1 i x.1, (actHom h p.2).hom.map x.1 x.2⟩ else p

section Act

variable {i : U →ₗᵢ[ℝ] E} {p p' : LevelPoint Z.obj} {x x' : LevelPoint (sphere U).obj}

theorem act_eq (h : ∀ a, i a ∈ p.1.1ᗮ) :
    act i p x = ⟨addLevel p.1 i x.1, (actHom h p.2).hom.map x.1 x.2⟩ :=
  dif_pos h

theorem act_base_left (h : p.2 = Z.obj.base p.1) :
    (act i p x).2 = Z.obj.base (act i p x).1 := by
  by_cases hp : ∀ a, i a ∈ p.1.1ᗮ
  · obtain ⟨L, z⟩ := p
    obtain rfl : z = Z.obj.base L := h
    rw [act_eq hp]
    exact actHom_base hp x.1 x.2
  · rwa [act, dif_neg hp]

theorem act_base_right (h : ∀ a, i a ∈ p.1.1ᗮ) (hx : x.2 = (sphere U).obj.base x.1) :
    (act i p x).2 = Z.obj.base (act i p x).1 := by
  obtain ⟨V, x⟩ := x
  obtain rfl : x = (sphere U).obj.base V := hx
  rw [act_eq h]
  exact (actHom h p.2).hom.map_base V

/-- `(p + b) (x + a) = p x + (b + i a)`. -/
theorem act_shift (h : ∀ a, i a ∈ p.1.1ᗮ) (h' : ∀ a, i a ∈ p'.1.1ᗮ) {b : E} {a : U}
    (hp : IsShift p b p') (hx : IsShift x a x') :
    IsShift (act i p x) (b + i a) (act i p' x') := by
  obtain ⟨L, z⟩ := p
  obtain ⟨L', z'⟩ := p'
  obtain ⟨V, x⟩ := x
  obtain ⟨V', x'⟩ := x'
  obtain ⟨hp, hb, rfl⟩ : ∃ (h : L.1 ≤ L'.1) (hb : b ∈ L'.1 ⊓ L.1ᗮ),
    Z.obj.structureMap L L' h (z, OnePoint.some ⟨b, hb⟩) = z' := hp
  obtain ⟨hx, ha, rfl⟩ : ∃ (h : V.1 ≤ V'.1) (ha : a ∈ V'.1 ⊓ V.1ᗮ),
    (sphere U).obj.structureMap V V' h (x, OnePoint.some ⟨a, ha⟩) = x' := hx
  rw [act_eq h, act_eq h']
  have h1 : IsShift (X := Z.obj) ⟨addLevel L i V, (actHom h z).hom.map V x⟩ b
      ⟨addLevel L' i V, (actHom h' (Z.obj.structureMap L L' hp
        (z, OnePoint.some ⟨b, hb⟩))).hom.map V x⟩ :=
    ⟨addLevel_mono hp i le_rfl, shift_mem h' ⟨b, hb⟩ V, (actHom_shift h h' hp z ⟨b, hb⟩ V x).symm⟩
  exact h1.trans ⟨addLevel_mono le_rfl i hx, (mem_complement h' V V' _).2 ⟨a, ha, rfl⟩,
    (actHom_structureMap h' _ hx x ⟨a, ha⟩).symm⟩

/-- `p v = p + i v` for a vector `v`. -/
theorem act_point (h : ∀ a, i a ∈ p.1.1ᗮ) (V : allLevels U) (v : V.1) :
    IsShift p (i v) (act i p ⟨V, point V v⟩) := by
  rw [act_eq h]
  exact ⟨le_sup_left, (mem_complement_left h V _).2 ⟨v, v.2, rfl⟩, (actHom_point h p.2 V v).symm⟩

theorem map_act (f : Z ⟶ Z') :
    LevelPoint.map f.hom (act i p x) = act i (LevelPoint.map f.hom p) x := by
  by_cases h : ∀ a, i a ∈ p.1.1ᗮ
  · rw [act_eq h, act_eq (p := LevelPoint.map f.hom p) h]
    exact congrArg (Sigma.mk _) (map_actHom h f p.2 x.1 x.2)
  · rw [act, dif_neg h, act, dif_neg (by exact h)]

end Act

variable {ι : Type} {i : ι → U →ₗᵢ[ℝ] E}

variable (i) in
/-- The product `p x₁ ⋯ xₙ`. -/
def power (x : ι → LevelPoint (sphere U).obj) (l : List ι) (p : LevelPoint Z.obj) :
    LevelPoint Z.obj :=
  l.foldl (fun p j => act (i j) p (x j)) p

theorem map_power (f : Z ⟶ Z') (x : ι → LevelPoint (sphere U).obj) (l : List ι)
    (p : LevelPoint Z.obj) :
    LevelPoint.map f.hom (power i x l p) = power i x l (LevelPoint.map f.hom p) := by
  induction l generalizing p with
  | nil => rfl
  | cons j l ih => exact (ih _).trans (congrArg (power i x l) (map_act f))

variable (hi : ∀ j k, j ≠ k → ∀ a b, inner ℝ (i j a) (i k b) = 0)

include hi in
/-- If `L` is orthogonal to the image of `iₖ` then so is `L + iⱼV` for `j ≠ k`. -/
theorem orthogonal_addLevel {j k : ι} {l : List ι} (hl : (j :: l).Nodup) (hk : k ∈ l)
    {L : allLevels E} (hL : ∀ k ∈ j :: l, ∀ a, i k a ∈ L.1ᗮ) (V : allLevels U) (a : U) :
    i k a ∈ (addLevel L (i j) V).1ᗮ := by
  intro z hz
  obtain ⟨u, hu, _, ⟨v, -, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hz
  rw [inner_add_left, hL k (List.mem_cons_of_mem j hk) a u hu, zero_add]
  refine hi j k ?_ v a
  rintro rfl
  exact (List.nodup_cons.1 hl).1 hk

include hi in
/-- After a factor for `j` the level is still orthogonal to the images of the other `iₖ`. -/
theorem orthogonal_act {j : ι} {l : List ι} (hl : (j :: l).Nodup) {p : LevelPoint Z.obj}
    (hp : ∀ k ∈ j :: l, ∀ a, i k a ∈ p.1.1ᗮ) (x : LevelPoint (sphere U).obj) :
    ∀ k ∈ l, ∀ a, i k a ∈ (act (i j) p x).1.1ᗮ := by
  rw [act_eq (hp j List.mem_cons_self)]
  exact fun k hk => orthogonal_addLevel hi hl hk hp x.1

include hi in
/-- The level of the product `p x₁ ⋯ xₙ`. -/
theorem power_level (x : ι → LevelPoint (sphere U).obj) {l : List ι} (hl : l.Nodup)
    {p : LevelPoint Z.obj} (hp : ∀ j ∈ l, ∀ a, i j a ∈ p.1.1ᗮ) :
    (power i x l p).1.1 = p.1.1 ⊔ ⨆ j ∈ l, (x j).1.1.map (i j).toLinearMap := by
  induction l generalizing p with
  | nil => simp [power]
  | cons j l ih =>
    have hj := hp j List.mem_cons_self
    refine (ih (List.nodup_cons.1 hl).2 (orthogonal_act hi hl hp (x j))).trans ?_
    rw [act_eq hj]
    simp only [List.mem_cons, iSup_or, iSup_sup_eq, iSup_iSup_eq_left, sup_assoc]

include hi in
/-- A product with a base point among the factors is the base point. -/
theorem power_base (x : ι → LevelPoint (sphere U).obj) {l : List ι} (hl : l.Nodup)
    {p : LevelPoint Z.obj} (hp : ∀ j ∈ l, ∀ a, i j a ∈ p.1.1ᗮ)
    (h : p.2 = Z.obj.base p.1 ∨ ∃ j ∈ l, (x j).2 = (sphere U).obj.base (x j).1) :
    (power i x l p).2 = Z.obj.base (power i x l p).1 := by
  induction l generalizing p with
  | nil => exact h.resolve_right (by simp)
  | cons j l ih =>
    have hj := hp j List.mem_cons_self
    refine ih (List.nodup_cons.1 hl).2 (orthogonal_act hi hl hp (x j)) ?_
    obtain h | ⟨k, hk, h⟩ := h
    · exact .inl (act_base_left h)
    · obtain rfl | hk := List.mem_cons.1 hk
      · exact .inl (act_base_right hj h)
      · exact .inr ⟨k, hk, h⟩

include hi in
/-- `(p + b) (x₁ + a₁) ⋯ (xₙ + aₙ) = p x₁ ⋯ xₙ + (b + i₁ a₁ + ⋯ + iₙ aₙ)`. -/
theorem power_shift {x x' : ι → LevelPoint (sphere U).obj} {a : ι → U} {l : List ι} (hl : l.Nodup)
    {p p' : LevelPoint Z.obj} (hp : ∀ j ∈ l, ∀ a, i j a ∈ p.1.1ᗮ)
    (hp' : ∀ j ∈ l, ∀ a, i j a ∈ p'.1.1ᗮ) {b : E} (h : IsShift p b p')
    (hx : ∀ j, IsShift (x j) (a j) (x' j)) :
    IsShift (power i x l p) (b + (l.map fun j => i j (a j)).sum) (power i x' l p') := by
  induction l generalizing p p' b with
  | nil => simpa [power] using h
  | cons j l ih =>
    rw [List.map_cons, List.sum_cons, ← add_assoc]
    exact ih (List.nodup_cons.1 hl).2 (orthogonal_act hi hl hp (x j))
      (orthogonal_act hi hl hp' (x' j))
      (act_shift (hp j List.mem_cons_self) (hp' j List.mem_cons_self) h (hx j))

include hi in
/-- `p v₁ ⋯ vₙ = p + (i₁ v₁ + ⋯ + iₙ vₙ)` for vectors `vⱼ`. -/
theorem power_point (V : ι → allLevels U) (v : ∀ j, (V j).1) {l : List ι} (hl : l.Nodup)
    {p : LevelPoint Z.obj} (hp : ∀ j ∈ l, ∀ a, i j a ∈ p.1.1ᗮ) :
    IsShift p (l.map fun j => i j (v j)).sum
      (power i (fun j => ⟨V j, point (V j) (v j)⟩) l p) := by
  induction l generalizing p with
  | nil => exact IsShift.refl p
  | cons j l ih =>
    exact (act_point (hp j List.mem_cons_self) (V j) (v j)).trans
      (ih (List.nodup_cons.1 hl).2 (orthogonal_act hi hl hp _))

include hi in
/-- The product is continuous along compact Hausdorff spaces. -/
theorem exists_continuous_power {P : Type u} [TopologicalSpace P] [CompactSpace P] [T2Space P]
    {V : ι → allLevels U} (x : ∀ j, C(P, (sphere U).obj.space (V j))) {l : List ι} (hl : l.Nodup)
    {L : allLevels E} (z : C(P, Z.obj.space L)) (hL : ∀ j ∈ l, ∀ a, i j a ∈ L.1ᗮ) :
    ∃ (L' : allLevels E) (z' : C(P, Z.obj.space L')),
      ∀ t, power i (fun j => ⟨V j, x j t⟩) l ⟨L, z t⟩ = ⟨L', z' t⟩ := by
  induction l generalizing L with
  | nil => exact ⟨L, z, fun _ => rfl⟩
  | cons j l ih =>
    have hj := hL j List.mem_cons_self
    obtain ⟨L', z', h⟩ := ih (List.nodup_cons.1 hl).2 (L := addLevel L (i j) (V j))
      ⟨fun t => (actHom hj (z t)).hom.map (V j) (x j t), continuous_actHom hj z (x j)⟩
      fun k hk => orthogonal_addLevel hi hl hk hL (V j)
    exact ⟨L', z', fun t => (congrArg (power i _ l) (act_eq hj)).trans (h t)⟩

end ComplementaryLemmas.Sphere
