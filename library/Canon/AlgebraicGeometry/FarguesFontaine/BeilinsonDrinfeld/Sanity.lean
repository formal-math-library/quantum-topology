import Canon.AlgebraicGeometry.FarguesFontaine.BeilinsonDrinfeld
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Algebra.Group.Pi.Units

universe u

open CategoryTheory PeriodSheaf LaurentPolynomial TensorProduct

noncomputable section

/-- `𝔾_m` over a ring `O`, the group functor `R ↦ Rˣ`. -/
local notation "𝔾ₘ[" O "]" => forget₂ (CommAlgCat O) CommRingCat ⋙
  forget₂ CommRingCat CommMonCat ⋙ forget₂ CommMonCat MonCat ⋙ MonCat.units

/-- The inclusion `B_dR⁺ → B_dR`. -/
local notation "ι⁺" O:max θ:max ξ:max =>
  CommAlgCat.ofHom (IsScalarTower.toAlgHom O (BdRPlus θ) (BdR θ ξ))

namespace AlgebraicGroup.BeilinsonDrinfeldSanity

section Generic

variable (O : Type u) [CommRing O] (G : CommAlgCat.{u} O ⥤ GrpCat.{u}) {A : Type u} [CommRing A]
  [Algebra O A]

/-- If `ξ` is a unit of `B_dR⁺` (empty divisor), `L⁺G → LG` is onto. -/
theorem surjective_of_isUnit {C : Type u} [CommRing C] (θ : A →+* C) (ξ : A)
    (hξ : IsUnit (algebraMap A (BdRPlus θ) ξ)) : Function.Surjective (G.map (ι⁺ O θ ξ)).hom := by
  let e : BdRPlus θ ≃ₐ[BdRPlus θ] BdR θ ξ := IsLocalization.atUnits (BdRPlus θ)
    (Submonoid.powers (algebraMap A (BdRPlus θ) ξ)) (Submonoid.powers_le.2 hξ)
  have hbij : Function.Bijective (IsScalarTower.toAlgHom O (BdRPlus θ) (BdR θ ξ)) := e.bijective
  let φ : BdRPlus θ ≃ₐ[O] BdR θ ξ := AlgEquiv.ofBijective _ hbij
  have h1 : CommAlgCat.ofHom (φ.symm : BdR θ ξ →ₐ[O] BdRPlus θ) ≫ ι⁺ O θ ξ = 𝟙 _ := by
    exact CommAlgCat.hom_ext (AlgHom.ext fun x => φ.apply_symm_apply x)
  intro g
  refine ⟨(G.map (CommAlgCat.ofHom (φ.symm : BdR θ ξ →ₐ[O] BdRPlus θ))).hom g, ?_⟩
  rw [← MonoidHom.comp_apply, ← GrpCat.hom_comp, ← G.map_comp, h1, G.map_id]
  rfl

/-- Over a field `k` the one-point Beilinson–Drinfeld Grassmannian is the library's
`B_dR⁺`-affine Grassmannian `Gr_G`, term for term.
Catalogue: nt-def-beilinson-drinfeld-grassmannian-4. -/
theorem beilinsonDrinfeldGrassmannian_eq_bdRAffineGrassmannian {k : Type u} [Field k]
    (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) {A C : Type u} [CommRing A] [CommRing C] [Algebra k A]
    (θ : A →+* C) (ξ : A) : BeilinsonDrinfeldGrassmannian k G θ ξ = BdRAffineGrassmannian G θ ξ :=
  rfl

/-- The trivial cocharacter `t ↦ 1` of `G` over `O`. -/
def trivialGm : 𝔾ₘ[O] ⟶ G where
  app _ := GrpCat.ofHom 1
  naturality _ _ f := GrpCat.hom_ext (MonoidHom.ext fun _ => (map_one (G.map f).hom).symm)

/-- A point in the cell of the trivial cocharacter comes from `L⁺G`. -/
theorem mem_range_of_mk_mem_cell_trivialGm {C : Type u} [CommRing C] (θ : A →+* C) (ξ : A)
    (g : G.obj (CommAlgCat.of O (BdR θ ξ)))
    (hg : (QuotientGroup.mk g : BeilinsonDrinfeldGrassmannian O G θ ξ) ∈
      beilinsonDrinfeldCell O G (trivialGm O G) θ ξ) : g ∈ (G.map (ι⁺ O θ ξ)).hom.range := by
  obtain ⟨h, hh⟩ := hg
  have h1 := QuotientGroup.eq.1 hh
  change ((G.map (ι⁺ O θ ξ)).hom h * (1 : G.obj (CommAlgCat.of O (BdR θ ξ)))⁻¹)⁻¹ * g ∈ _ at h1
  rw [inv_one, mul_one] at h1
  exact (Subgroup.mul_mem_cancel_left _ (inv_mem (MonoidHom.mem_range.2 ⟨h, rfl⟩))).1 h1

/-- The image of a point of `L⁺G` under a map `B_dR → B_dR'` carrying `B_dR⁺` into `B_dR'⁺` lies in
the cell of the trivial cocharacter. -/
theorem map_mem_cell_trivialGm {C A' C' : Type u} [CommRing C] [CommRing A'] [CommRing C']
    [Algebra O A'] (θ : A →+* C) (ξ : A) (θ' : A' →+* C') (ξ' : A')
    (φ : CommAlgCat.of O (BdR θ ξ) ⟶ CommAlgCat.of O (BdR θ' ξ'))
    (f : CommAlgCat.of O (BdRPlus θ) ⟶ CommAlgCat.of O (BdRPlus θ'))
    (e : ι⁺ O θ ξ ≫ φ = f ≫ ι⁺ O θ' ξ') (h : G.obj (CommAlgCat.of O (BdRPlus θ))) :
    (QuotientGroup.mk ((G.map φ).hom ((G.map (ι⁺ O θ ξ)).hom h)) :
      BeilinsonDrinfeldGrassmannian O G θ' ξ') ∈
        beilinsonDrinfeldCell O G (trivialGm O G) θ' ξ' := by
  refine ⟨(G.map f).hom h, ?_⟩
  change (QuotientGroup.mk ((G.map (ι⁺ O θ' ξ')).hom ((G.map f).hom h) *
    (1 : G.obj (CommAlgCat.of O (BdR θ' ξ')))⁻¹) : BeilinsonDrinfeldGrassmannian O G θ' ξ') = _
  rw [inv_one, mul_one]
  have := congrArg (fun k => (G.map k).hom h) e
  simp only [Functor.map_comp, GrpCat.hom_comp, MonoidHom.comp_apply] at this
  rw [this]

/-- Degenerate case: if the equation `ξ` of `S^♯` is a unit of `B_dR⁺` (the divisor is empty),
`Gr_{G}` over that point is a single point. Catches a carrier that is not `LG` modulo `L⁺G`.
Catalogue: nt-def-beilinson-drinfeld-grassmannian-4. -/
theorem subsingleton_of_isUnit {C : Type u} [CommRing C] (θ : A →+* C) (ξ : A)
    (hξ : IsUnit (algebraMap A (BdRPlus θ) ξ)) :
    Subsingleton (BeilinsonDrinfeldGrassmannian O G θ ξ) := by
  refine ⟨fun y z => ?_⟩
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
  obtain ⟨g', rfl⟩ := QuotientGroup.mk_surjective z
  rw [QuotientGroup.eq]
  exact surjective_of_isUnit O G θ ξ hξ _

/-- Degenerate case `m = 0`: with no untilts the divisor is empty and `Gr_{G,(Spd O)⁰}` is a
point. Catalogue: nt-def-beilinson-drinfeld-grassmannian-6. -/
theorem subsingleton_pi_zero {C : Fin 0 → Type u} [∀ i, CommRing (C i)] (θ : ∀ i, A →+* C i)
    (ξ : Fin 0 → A) : Subsingleton (BeilinsonDrinfeldGrassmannian.pi O G θ ξ) :=
  subsingleton_of_isUnit O G _ _ (by rw [Fin.prod_univ_zero, map_one]; exact isUnit_one)

/-- If `ξ₀` is a unit of `B_D⁺` (the first gluing has no pole), every point of `G̃r` has a
representative with `g₁ = 1`: the first gluing can be absorbed by `h₁ ∈ L⁺G`.
Catalogue: nt-def-convolution-beilinson-drinfeld-grassmannian. -/
theorem exists_rep_zero_eq_one {m : ℕ} {C : Fin (m + 1) → Type u} [∀ i, CommRing (C i)]
    (θ : ∀ i, A →+* C i) (ξ : Fin (m + 1) → A)
    (hξ : IsUnit (algebraMap A (BdRPlus (RingHom.pi θ)) (ξ 0)))
    (z : ConvolutionBeilinsonDrinfeldGrassmannian O G θ ξ) : ∃ g, Quot.mk _ g = z ∧ g 0 = 1 := by
  obtain ⟨g⟩ := z
  obtain ⟨h0, hh0⟩ := surjective_of_isUnit O G (RingHom.pi θ) (ξ 0) hξ (g 0)⁻¹
  let h : Fin (m + 1) → G.obj (CommAlgCat.of O (BdRPlus (RingHom.pi θ))) :=
    Fin.cons h0 fun _ => 1
  refine ⟨fun i => ((G.map (ι⁺ O (RingHom.pi θ) (ξ i))).hom
      ((Fin.cons 1 h : Fin (m + 2) → _) i.castSucc))⁻¹ * g i *
        (G.map (ι⁺ O (RingHom.pi θ) (ξ i))).hom (h i), Eq.symm (Quot.sound ⟨h, fun i => rfl⟩), ?_⟩
  simp only [Fin.castSucc_zero, Fin.cons_zero, map_one, inv_one, one_mul, h, hh0,
    mul_inv_cancel]

/-- Over the diagonal (`ξᵢ = ξ₀`), the convolution map `(g₁, g₂) ↦ g₁ g₂ L⁺G` to `Gr_G` is well
defined. Catches the untwisted action `gᵢ ↦ gᵢ hᵢ` and the opposite action.
Catalogue: nt-def-convolution-beilinson-drinfeld-grassmannian-2. -/
theorem exists_convolution_map_two {C : Fin 2 → Type u} [∀ i, CommRing (C i)]
    (θ : ∀ i, A →+* C i) (ξ₀ : A) :
    ∃ F : ConvolutionBeilinsonDrinfeldGrassmannian O G θ (fun _ => ξ₀) →
        BeilinsonDrinfeldGrassmannian O G (RingHom.pi θ) ξ₀,
      ∀ g, F (Quot.mk _ g) = QuotientGroup.mk (g 0 * g 1) := by
  refine ⟨Quot.lift (fun g => (QuotientGroup.mk (g 0 * g 1) :
    BeilinsonDrinfeldGrassmannian O G (RingHom.pi θ) ξ₀)) ?_, fun _ => rfl⟩
  rintro g g' ⟨h, hh⟩
  show (QuotientGroup.mk (g 0 * g 1) : BeilinsonDrinfeldGrassmannian O G (RingHom.pi θ) ξ₀) =
    QuotientGroup.mk (g' 0 * g' 1)
  have e1 : (Fin.castSucc (1 : Fin 2) : Fin 3) = Fin.succ 0 := rfl
  rw [hh 0, hh 1, QuotientGroup.eq, e1, Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ]
  refine ⟨h 1, ?_⟩
  simp only [map_one, inv_one, one_mul]
  group

/-- Sign of the cells: the point `µ(ξ)⁻¹ L⁺G` lies in the cell of `µ` (Caraiani–Scholze sign).
Catches the opposite sign `µ(ξ)`, under which for `𝔾_m` it lies in the cell of `-µ`.
Catalogue: nt-def-beilinson-drinfeld-schubert-variety. -/
theorem mk_inv_mem_cell (μ : 𝔾ₘ[O] ⟶ G) {C : Type u} [CommRing C] (θ : A →+* C) (ξ : A) :
    (QuotientGroup.mk ((μ.app (CommAlgCat.of O (BdR θ ξ))).hom
      (show (BdR θ ξ)ˣ from (IsLocalization.Away.algebraMap_isUnit (S := BdR θ ξ)
        (algebraMap A (BdRPlus θ) ξ)).unit))⁻¹ : BeilinsonDrinfeldGrassmannian O G θ ξ) ∈
      beilinsonDrinfeldCell O G μ θ ξ :=
  ⟨1, by simp⟩

variable {O G} {Λ : Type*} [AddCommGroup Λ] (Φ dom : Set Λ) (ι : Λ → (𝔾ₘ[O] ⟶ G)) {m : ℕ}
  {C : Fin m → Type u} [∀ i, CommRing (C i)] (θ : ∀ i, A →+* C i) (ξ : Fin m → A)
  {X : Type u} {Y : X → Type u} {Ax Cx : ∀ x, Y x → Type u} [∀ x y, CommRing (Ax x y)]
  [∀ x y, CommRing (Cx x y)] [∀ x y, Algebra O (Ax x y)] {θx : ∀ x y, Ax x y →+* Cx x y}
  {ξx : ∀ x y, Ax x y} (a : ∀ x, Fin m → Y x)
  (f : ∀ x y, BdRPlus (RingHom.pi θ) →ₐ[O] BdRPlus (θx x y))
  (hf : ∀ x j, ∃ u : (BdRPlus (θx x (a x j)))ˣ, f x (a x j) (algebraMap A _ (ξ j)) =
    algebraMap (Ax x (a x j)) _ (ξx x (a x j)) * u)
  (hf' : ∀ x y j, a x j ≠ y → IsUnit (f x y (algebraMap A _ (ξ j))))

/-- The map `B_D → B_dR(y)` induced by a lawful point datum: the `φ` of
`beilinsonDrinfeldSchubertVariety`. -/
def pointMap (x : X) (y : Y x) : BdR (RingHom.pi θ) (∏ i, ξ i) →ₐ[O] BdR (θx x y) (ξx x y) :=
  IsLocalization.Away.liftAlgHom (algebraMap A (BdRPlus (RingHom.pi θ)) (∏ i, ξ i))
    (f := (IsScalarTower.toAlgHom O _ (BdR (θx x y) (ξx x y))).comp (f x y)) (by
      rw [map_prod, map_prod, IsUnit.prod_univ_iff]
      intro j
      by_cases h : a x j = y
      · subst h
        obtain ⟨u, hu⟩ := hf x j
        rw [AlgHom.comp_apply, hu, map_mul]
        exact (IsLocalization.Away.algebraMap_isUnit _).mul (u.isUnit.map (algebraMap _ _))
      · exact (hf' x y j h).map (IsScalarTower.toAlgHom O _ (BdR (θx x y) (ξx x y))))

theorem pointMap_algebraMap (x : X) (y : Y x) (b : BdRPlus (RingHom.pi θ)) :
    pointMap θ ξ a f hf hf' x y (algebraMap _ _ b) = algebraMap _ _ (f x y b) := by
  rw [pointMap, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
  rfl

/-- The point map restricts to `f x y` on `B_D⁺`. -/
theorem pointMap_comp (x : X) (y : Y x) :
    ι⁺ O (RingHom.pi θ) (∏ i, ξ i) ≫ CommAlgCat.ofHom (pointMap θ ξ a f hf hf' x y) =
      CommAlgCat.ofHom (f x y) ≫ ι⁺ O (θx x y) (ξx x y) :=
  CommAlgCat.hom_ext (AlgHom.ext fun b => pointMap_algebraMap θ ξ a f hf hf' x y b)

/-- The map `B_D⁺[1/ξᵢ] → B_D → B_dR(y)` of `convolutionBeilinsonDrinfeldSchubertVariety`. -/
def convPointMap (x : X) (y : Y x) (i : Fin m) :
    BdR (RingHom.pi θ) (ξ i) →ₐ[O] BdR (θx x y) (ξx x y) :=
  (pointMap θ ξ a f hf hf' x y).comp (IsLocalization.Away.liftAlgHom (S := BdR (RingHom.pi θ) (ξ i))
    (algebraMap A (BdRPlus (RingHom.pi θ)) (ξ i))
    (f := IsScalarTower.toAlgHom O _ (BdR (RingHom.pi θ) (∏ j, ξ j)))
    (isUnit_of_dvd_unit (map_dvd _ (map_dvd _ (Finset.dvd_prod_of_mem ξ (Finset.mem_univ i))))
      (IsLocalization.Away.algebraMap_isUnit _)))

theorem convPointMap_algebraMap (x : X) (y : Y x) (i : Fin m) (b : BdRPlus (RingHom.pi θ)) :
    convPointMap θ ξ a f hf hf' x y i (algebraMap _ _ b) = algebraMap _ _ (f x y b) := by
  refine (congrArg (pointMap θ ξ a f hf hf' x y) ?_).trans
    (pointMap_algebraMap θ ξ a f hf hf' x y b)
  erw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
  · rfl
  · exact isUnit_of_dvd_unit (map_dvd _ (map_dvd _ (Finset.dvd_prod_of_mem ξ
      (Finset.mem_univ i)))) (IsLocalization.Away.algebraMap_isUnit _)

/-- Degenerate case: with no geometric points (`S = ∅`) the bound is vacuous and
`Gr_{≤µ•} = Gr`. Catalogue: nt-def-beilinson-drinfeld-schubert-variety-2. -/
theorem beilinsonDrinfeldSchubertVariety_of_isEmpty [IsEmpty X] (μ : Fin m → Λ) :
    beilinsonDrinfeldSchubertVariety Φ dom ι μ θ ξ a f hf hf' = Set.univ :=
  Set.eq_univ_of_forall fun _ x => isEmptyElim x

open Classical in
/-- Collision: where `S₁^♯ = S₂^♯` the bound at that point is `µ₁ + µ₂`, so a point lying in the
cell of `µ₁ + µ₂` at every geometric point is in `Gr_{≤(µ₁, µ₂)}`. Catches the bound `µᵢ` alone, which is the convolution bound, not the Beilinson–Drinfeld one.
Catalogue: nt-def-beilinson-drinfeld-schubert-variety-2. -/
theorem mem_beilinsonDrinfeldSchubertVariety_of_collision {C : Fin 2 → Type u}
    [∀ i, CommRing (C i)] (θ : ∀ i, A →+* C i) (ξ : Fin 2 → A) (a : ∀ x, Fin 2 → Y x)
    (f : ∀ x y, BdRPlus (RingHom.pi θ) →ₐ[O] BdRPlus (θx x y))
    (hf : ∀ x j, ∃ u : (BdRPlus (θx x (a x j)))ˣ, f x (a x j) (algebraMap A _ (ξ j)) =
      algebraMap (Ax x (a x j)) _ (ξx x (a x j)) * u)
    (hf' : ∀ x y j, a x j ≠ y → IsUnit (f x y (algebraMap A _ (ξ j))))
    (ha : ∀ x, a x 0 = a x 1) (μ : Fin 2 → Λ) (hd : μ 0 + μ 1 ∈ dom)
    (z : BeilinsonDrinfeldGrassmannian.pi O G θ ξ)
    (hz : ∀ x i (g : G.obj (CommAlgCat.of O (BdR (RingHom.pi θ) (∏ i, ξ i)))),
      (QuotientGroup.mk g : BeilinsonDrinfeldGrassmannian.pi O G θ ξ) = z →
      QuotientGroup.mk ((G.map (CommAlgCat.ofHom (pointMap θ ξ a f hf hf' x (a x i)))).hom g) ∈
        beilinsonDrinfeldCell O G (ι (μ 0 + μ 1)) (θx x (a x i)) (ξx x (a x i))) :
    z ∈ beilinsonDrinfeldSchubertVariety Φ dom ι μ θ ξ a f hf hf' := by
  intro x i g hg
  refine ⟨μ 0 + μ 1, hd, ?_, hz x i g hg⟩
  have hall : ∀ j, a x j = a x 0 := fun j => by
    fin_cases j
    · rfl
    · exact (ha x).symm
  show _ - _ ∈ _
  rw [Finset.filter_true_of_mem fun j _ => (hall j).trans (hall i).symm, Fin.sum_univ_two,
    sub_self]
  exact zero_mem _

/-- The base point lies in `Gr_{≤0}` at every lawful point datum (`0` dominant, `ι 0` trivial):
the point maps carry `B_D⁺` into `B_dR⁺(y)`, so the trivial torsor stays trivial. Catches point
maps not tied to `B_D⁺`. Catalogue: nt-def-beilinson-drinfeld-schubert-variety-3. -/
theorem one_mem_beilinsonDrinfeldSchubertVariety_zero (h0 : (0 : Λ) ∈ dom)
    (hι : ι 0 = trivialGm O G) :
    (QuotientGroup.mk 1 : BeilinsonDrinfeldGrassmannian.pi O G θ ξ) ∈
      beilinsonDrinfeldSchubertVariety Φ dom ι (fun _ => 0) θ ξ a f hf hf' := by
  intro x i g hg
  refine ⟨0, h0, ?_, ?_⟩
  · show _ - 0 ∈ _
    rw [Finset.sum_const_zero, sub_zero]
    exact zero_mem _
  · have hr : g ∈ (G.map (ι⁺ O (RingHom.pi θ) (∏ i, ξ i))).hom.range := by
      have h1 := QuotientGroup.eq.1 hg
      rwa [mul_one, inv_mem_iff] at h1
    obtain ⟨h, rfl⟩ := hr
    rw [hι]
    exact map_mem_cell_trivialGm O G _ _ _ _ _ _ (pointMap_comp θ ξ a f hf hf' x (a x i)) h

/-- Monotonicity in `µ•`: `G̃r_{≤µ•} ⊆ G̃r_{≤µ'•}` when `µᵢ ≤ µ'ᵢ` in the Bruhat order. Catches the
reversed inequality `µᵢ ≤ µ'`. Catalogue: nt-def-beilinson-drinfeld-schubert-variety-3. -/
theorem convolutionBeilinsonDrinfeldSchubertVariety_mono {μ₁ μ₂ : Fin m → Λ}
    (h : ∀ i, BruhatLE Φ (μ₁ i) (μ₂ i)) :
    convolutionBeilinsonDrinfeldSchubertVariety Φ dom ι μ₁ θ ξ a f hf hf' ⊆
      convolutionBeilinsonDrinfeldSchubertVariety Φ dom ι μ₂ θ ξ a f hf hf' := by
  intro z hz g hg x i
  obtain ⟨μ', hd, hle, hc⟩ := hz g hg x i
  refine ⟨μ', hd, ?_, hc⟩
  unfold BruhatLE at h hle ⊢
  rw [← sub_add_sub_cancel (μ₂ i) (μ₁ i) μ']
  exact add_mem (h i) hle

/-- Degenerate case `m = 0`: `G̃r_{≤()}` is all of the one-point `G̃r⁰`.
Catalogue: nt-def-beilinson-drinfeld-schubert-variety-3. -/
theorem convolutionBeilinsonDrinfeldSchubertVariety_zero {C : Fin 0 → Type u}
    [∀ i, CommRing (C i)] (θ : ∀ i, A →+* C i) (ξ : Fin 0 → A) (a : ∀ x, Fin 0 → Y x)
    (f : ∀ x y, BdRPlus (RingHom.pi θ) →ₐ[O] BdRPlus (θx x y))
    (hf : ∀ x j, ∃ u : (BdRPlus (θx x (a x j)))ˣ, f x (a x j) (algebraMap A _ (ξ j)) =
      algebraMap (Ax x (a x j)) _ (ξx x (a x j)) * u)
    (hf' : ∀ x y j, a x j ≠ y → IsUnit (f x y (algebraMap A _ (ξ j)))) (μ : Fin 0 → Λ) :
    convolutionBeilinsonDrinfeldSchubertVariety Φ dom ι μ θ ξ a f hf hf' = Set.univ :=
  Set.eq_univ_of_forall fun _ _ _ _ i => i.elim0

/-- A representative of the base point of `G̃r` has every `gᵢ` in `L⁺G`. -/
theorem mem_range_of_quot_mk_eq_one (g : ∀ i, G.obj (CommAlgCat.of O (BdR (RingHom.pi θ) (ξ i))))
    (hg : (Quot.mk _ g : ConvolutionBeilinsonDrinfeldGrassmannian O G θ ξ) = Quot.mk _ fun _ => 1)
    (i : Fin m) : g i ∈ (G.map (ι⁺ O (RingHom.pi θ) (ξ i))).hom.range := by
  have hP := congrArg (Quot.lift (fun g : ∀ i, G.obj (CommAlgCat.of O (BdR (RingHom.pi θ) (ξ i))) =>
    ∀ i, g i ∈ (G.map (ι⁺ O (RingHom.pi θ) (ξ i))).hom.range) ?_) hg
  · exact (cast hP.symm fun _ => one_mem _) i
  · rintro g₁ g₂ ⟨h, hh⟩
    refine propext (forall_congr' fun j => ?_)
    rw [hh j, Subgroup.mul_mem_cancel_right _ (MonoidHom.mem_range.2 ⟨h j, rfl⟩),
      Subgroup.mul_mem_cancel_left _ (inv_mem (MonoidHom.mem_range.2 ⟨_, rfl⟩))]

/-- The base point lies in `G̃r_{≤0}` at every lawful point datum (`0` dominant, `ι 0` trivial).
Catches point maps not tied to `B_D⁺`. Catalogue: nt-def-beilinson-drinfeld-schubert-variety-3. -/
theorem one_mem_convolutionBeilinsonDrinfeldSchubertVariety_zero (h0 : (0 : Λ) ∈ dom)
    (hι : ι 0 = trivialGm O G) :
    (Quot.mk _ fun _ => 1 : ConvolutionBeilinsonDrinfeldGrassmannian O G θ ξ) ∈
      convolutionBeilinsonDrinfeldSchubertVariety Φ dom ι (fun _ => 0) θ ξ a f hf hf' := by
  intro g hg x i
  refine ⟨0, h0, ?_, ?_⟩
  · show (0 : Λ) - 0 ∈ _
    rw [sub_zero]
    exact zero_mem _
  · obtain ⟨h, hh⟩ := mem_range_of_quot_mk_eq_one θ ξ g hg i
    rw [← hh, hι]
    exact map_mem_cell_trivialGm O G _ _ _ _ _ (CommAlgCat.ofHom (f x (a x i)))
      (CommAlgCat.hom_ext (AlgHom.ext fun b =>
        convPointMap_algebraMap θ ξ a f hf hf' x (a x i) i b)) h

end Generic

section Gm

/-- `θ = ev₀ : ℚ[X] → ℚ`, an equal-characteristic stand-in for Fontaine's `θ`. -/
abbrev evalZero : Polynomial ℚ →+* ℚ := Polynomial.evalRingHom 0

theorem ker_evalZero : RingHom.ker evalZero = Ideal.span {Polynomial.X} := by
  rw [Polynomial.ker_evalRingHom, map_zero, sub_zero]

variable {C : Type} [CommRing C] (θ : Polynomial ℚ →+* C)
  (hI : RingHom.ker θ = Ideal.span {Polynomial.X})
include hI

theorem X_mem_nonZeroDivisors :
    algebraMap (Polynomial ℚ) (BdRPlus θ) Polynomial.X ∈ nonZeroDivisors (BdRPlus θ) := by
  have hpow : ∀ n, RingHom.ker θ ^ n = Ideal.span {Polynomial.X ^ n} := fun n => by
    rw [hI, Ideal.span_singleton_pow]
  rw [mem_nonZeroDivisors_iff_right]
  intro a ha
  obtain ⟨s, rfl⟩ := AdicCompletion.mk_surjective _ _ a
  apply AdicCompletion.ext_evalₐ
  intro n
  rw [AdicCompletion.evalₐ_mk, map_zero, Ideal.Quotient.eq_zero_iff_mem]
  have h1 := congrArg (AdicCompletion.evalₐ (RingHom.ker θ) (n + 1)) ha
  rw [map_mul, map_zero, AdicCompletion.evalₐ_mk, AlgHom.commutes, Ideal.Quotient.algebraMap_eq,
    ← map_mul, Ideal.Quotient.eq_zero_iff_mem, hpow, Ideal.mem_span_singleton, pow_succ] at h1
  have h2 : s.val (n + 1) ∈ RingHom.ker θ ^ n := by
    rw [hpow, Ideal.mem_span_singleton]
    exact (mul_dvd_mul_iff_right Polynomial.X_ne_zero).1 h1
  have h3 := AdicCompletion.AdicCauchySequence.mk_eq_mk (I := RingHom.ker θ) (Nat.le_succ n) s
  rw [Submodule.Quotient.eq, smul_eq_mul, Ideal.mul_top] at h3
  simpa using sub_mem h2 h3

theorem not_isUnit_X : ¬ IsUnit (algebraMap (Polynomial ℚ) (BdRPlus θ) Polynomial.X) := by
  intro hu
  have hX : Polynomial.X ∈ RingHom.ker θ := hI ▸ Ideal.mem_span_singleton_self _
  have hI' : RingHom.ker θ ≠ ⊤ := by
    rw [hI, Ne, Ideal.span_singleton_eq_top]; exact Polynomial.not_isUnit_X
  let ev := (AdicCompletion.evalₐ (RingHom.ker θ) 1).toRingHom
  have h0 : ev (algebraMap (Polynomial ℚ) (BdRPlus θ) Polynomial.X) = 0 := by
    simp only [ev, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes,
      Ideal.Quotient.algebraMap_eq, pow_one, Ideal.Quotient.eq_zero_iff_mem]
    exact hX
  have : Nontrivial (Polynomial ℚ ⧸ RingHom.ker θ ^ 1) := by
    rw [pow_one]; exact Ideal.Quotient.nontrivial_iff.2 hI'
  exact not_isUnit_zero (h0 ▸ hu.map ev)

/-- For `𝔾_m` at `(θ, ξ)` with `ker θ = (X)`, `X ∣ ξ` and `ξ` a nonzerodivisor of `B_dR⁺`, the
class of `X ∈ B_dR^×` is not the base point. -/
theorem exists_ne_one (ξ : Polynomial ℚ) (hd : Polynomial.X ∣ ξ)
    (hξ : algebraMap (Polynomial ℚ) (BdRPlus θ) ξ ∈ nonZeroDivisors (BdRPlus θ)) :
    Nontrivial (BeilinsonDrinfeldGrassmannian ℚ 𝔾ₘ[ℚ] θ ξ) := by
  have hu : IsUnit (algebraMap (BdRPlus θ) (BdR θ ξ)
      (algebraMap (Polynomial ℚ) (BdRPlus θ) Polynomial.X)) :=
    isUnit_of_dvd_unit (map_dvd _ (map_dvd _ hd)) (IsLocalization.Away.algebraMap_isUnit _)
  refine ⟨QuotientGroup.mk 1, QuotientGroup.mk hu.unit, fun h => ?_⟩
  obtain ⟨v, hv⟩ := QuotientGroup.eq.1 h
  have hv' : algebraMap (BdRPlus θ) (BdR θ ξ) (Units.val (α := BdRPlus θ) v) =
      Units.val (α := BdR θ ξ) (1⁻¹ * hu.unit) := congrArg (Units.val (α := BdR θ ξ)) hv
  rw [inv_one, one_mul, IsUnit.unit_spec] at hv'
  have hinj : Function.Injective (algebraMap (BdRPlus θ) (BdR θ ξ)) :=
    IsLocalization.injective (M := Submonoid.powers (algebraMap _ (BdRPlus θ) ξ)) (BdR θ ξ)
      (Submonoid.powers_le.2 hξ)
  exact not_isUnit_X θ hI (hinj hv' ▸ Units.isUnit (M := BdRPlus θ) v)

/-- A unit of `B_dR = B_dR⁺[1/X]` that is the image of a multiple of `X` does not come from
`L⁺𝔾_m`. -/
theorem unit_not_mem_range (p : Polynomial ℚ) (hp : Polynomial.X ∣ p)
    {u : 𝔾ₘ[ℚ].obj (CommAlgCat.of ℚ (BdR θ Polynomial.X))}
    (hu : Units.val (α := BdR θ Polynomial.X) u =
      algebraMap (BdRPlus θ) _ (algebraMap (Polynomial ℚ) _ p)) :
    u ∉ (𝔾ₘ[ℚ].map (ι⁺ ℚ θ Polynomial.X)).hom.range := by
  rintro ⟨v, hv⟩
  have hv' : algebraMap (BdRPlus θ) (BdR θ Polynomial.X) (Units.val (α := BdRPlus θ) v) =
      Units.val (α := BdR θ Polynomial.X) u := congrArg (Units.val (α := BdR θ Polynomial.X)) hv
  rw [hu] at hv'
  have hinj : Function.Injective (algebraMap (BdRPlus θ) (BdR θ Polynomial.X)) :=
    IsLocalization.injective (M := Submonoid.powers (algebraMap _ (BdRPlus θ) Polynomial.X)) _
      (Submonoid.powers_le.2 (X_mem_nonZeroDivisors θ hI))
  exact not_isUnit_X θ hI (isUnit_of_dvd_unit (map_dvd _ hp)
    (hinj hv' ▸ Units.isUnit (M := BdRPlus θ) v))

end Gm

/-- `Gr_{𝔾_m}` at `θ = ev₀ : ℚ[X] → ℚ`, `ξ = X` (`B_dR = ℚ((X))`) is not a point: the
class of `X` is `ξ^{-1}`-twisted away from the base point. Catches `B_dR⁺` in place of `B_dR`, under which the trivialisation has no pole and `Gr` is a point.
Catalogue: nt-def-beilinson-drinfeld-grassmannian-5. -/
theorem nontrivial_gm : Nontrivial (BeilinsonDrinfeldGrassmannian ℚ 𝔾ₘ[ℚ] evalZero Polynomial.X) :=
  exists_ne_one evalZero ker_evalZero _ dvd_rfl (X_mem_nonZeroDivisors evalZero ker_evalZero)

/-- Exclusion for the cells: for `𝔾_m` at `θ = ev₀`, `ξ = X`, the base point is not in the cell
of the identity cocharacter (that cell is the class of `X⁻¹`).
Catalogue: nt-def-beilinson-drinfeld-schubert-variety. -/
theorem one_not_mem_cell_id :
    (QuotientGroup.mk 1 : BeilinsonDrinfeldGrassmannian ℚ 𝔾ₘ[ℚ] evalZero Polynomial.X) ∉
      beilinsonDrinfeldCell ℚ 𝔾ₘ[ℚ] (𝟙 _) evalZero Polynomial.X := by
  rintro ⟨h, hh⟩
  have h1 := QuotientGroup.eq.1 hh
  rw [mul_one, mul_inv_rev, inv_inv] at h1
  have h2 := (Subgroup.mul_mem_cancel_right _ (inv_mem (MonoidHom.mem_range.2 ⟨h, rfl⟩))).1 h1
  exact unit_not_mem_range evalZero ker_evalZero Polynomial.X dvd_rfl (IsUnit.unit_spec _) h2

/-- The two colliding untilts `(ev₀, ev₀)`. -/
abbrev evalZeroPair : ∀ _ : Fin 2, Polynomial ℚ →+* ℚ := ![evalZero, evalZero]

/-- Their equations `(X, -X)`. -/
abbrev xiPair : Fin 2 → Polynomial ℚ := ![Polynomial.X, -Polynomial.X]

theorem ker_evalZeroPair : RingHom.ker (RingHom.pi evalZeroPair) = Ideal.span {Polynomial.X} := by
  rw [← ker_evalZero]
  ext x
  simp only [RingHom.mem_ker]
  constructor
  · intro hx; exact congrFun hx 0
  · intro hx; funext i; fin_cases i <;> exact hx

/-- Two colliding untilts `(ev₀, ev₀)` with equations `(X, -X)`: the two-point
`Gr_{𝔾_m}` has poles along `X · (-X)` and is not a point.
Catalogue: nt-def-beilinson-drinfeld-grassmannian-7. -/
theorem nontrivial_gm_pi :
    Nontrivial (BeilinsonDrinfeldGrassmannian.pi ℚ 𝔾ₘ[ℚ] evalZeroPair xiPair) := by
  have hp : ∏ i, xiPair i = Polynomial.X * -Polynomial.X := by
    simp [Fin.prod_univ_two]
  have hX := X_mem_nonZeroDivisors _ ker_evalZeroPair
  refine exists_ne_one _ ker_evalZeroPair (∏ i, xiPair i) (hp ▸ dvd_mul_right _ _) ?_
  rw [hp, map_mul, map_neg]
  refine mul_mem hX (mem_nonZeroDivisors_iff_right.2 fun z hz => ?_)
  rw [mul_neg, neg_eq_zero] at hz
  exact mem_nonZeroDivisors_iff_right.1 hX z hz

/-- The one geometric point of the collision `(ev₀, ev₀)`: one untilt `y` with `f = id`,
`ξ_y = X`; `X = X · 1` and `-X = X · (-1)`. -/
theorem collision_hf (_ : PUnit.{1}) (j : Fin 2) :
    ∃ u : (BdRPlus (RingHom.pi evalZeroPair))ˣ,
      algebraMap (Polynomial ℚ) (BdRPlus (RingHom.pi evalZeroPair)) (xiPair j) =
        algebraMap (Polynomial ℚ) _ Polynomial.X * u := by
  fin_cases j
  · exact ⟨1, by simp⟩
  · exact ⟨-1, by simp⟩

/-- `ξ₁ ξ₂` as a point of `𝔾_m(B_D)`. -/
def xiPairProd : 𝔾ₘ[ℚ].obj (CommAlgCat.of ℚ (BdR (RingHom.pi evalZeroPair) (∏ i, xiPair i))) :=
  (IsLocalization.Away.algebraMap_isUnit (S := BdR (RingHom.pi evalZeroPair) (∏ i, xiPair i))
    (algebraMap (Polynomial ℚ) (BdRPlus (RingHom.pi evalZeroPair)) (∏ i, xiPair i))).unit

/-- The tuple `(ξ₁⁻¹, 1)` of `G̃r`. -/
def xiFirstInv (i : Fin 2) :
    𝔾ₘ[ℚ].obj (CommAlgCat.of ℚ (BdR (RingHom.pi evalZeroPair) (xiPair i))) :=
  if i = 0 then
    (IsLocalization.Away.algebraMap_isUnit (S := BdR (RingHom.pi evalZeroPair) (xiPair i))
      (algebraMap (Polynomial ℚ) (BdRPlus (RingHom.pi evalZeroPair)) (xiPair i))).unit⁻¹
  else 1

variable {Λ : Type*} [AddCommGroup Λ] (dom : Set Λ) (ι : Λ → (𝔾ₘ[ℚ] ⟶ 𝔾ₘ[ℚ]))

/-- Exclusion for `Gr_{≤µ•}`: for `𝔾_m` (no coroots, `ι 0` trivial) at the lawful collision point
of `(ev₀, ev₀)`, `(X, -X)`, the class of `(ξ₁ ξ₂)⁻¹` is not in `Gr_{≤(0,0)}`: at the point it sits
in the cell of `1 + 1`, not of `0`. Catches a Schubert variety that bounds nothing.
Catalogue: nt-def-beilinson-drinfeld-schubert-variety-2. -/
theorem xiPairProd_inv_not_mem_beilinsonDrinfeldSchubertVariety (hι : ι 0 = trivialGm ℚ 𝔾ₘ[ℚ]) :
    (QuotientGroup.mk xiPairProd⁻¹ : BeilinsonDrinfeldGrassmannian.pi ℚ 𝔾ₘ[ℚ] evalZeroPair
      xiPair) ∉ beilinsonDrinfeldSchubertVariety ∅ dom ι (fun _ => 0) evalZeroPair xiPair
        (X := PUnit) (Y := fun _ => PUnit) (θx := fun _ _ => RingHom.pi evalZeroPair)
        (ξx := fun _ _ => Polynomial.X) (fun _ _ => PUnit.unit) (fun _ _ => AlgHom.id ℚ _)
        collision_hf fun _ _ _ h => (h (Subsingleton.elim _ _)).elim := by
  intro hz
  obtain ⟨μ', -, hle, hc⟩ := hz PUnit.unit 0 _ rfl
  have hμ : μ' = 0 := by
    simpa only [BruhatLE, Finset.sum_const_zero, zero_sub, AddSubmonoid.closure_empty,
      AddSubmonoid.mem_bot, neg_eq_zero] using hle
  subst hμ
  rw [hι] at hc
  have hr := mem_range_of_mk_mem_cell_trivialGm ℚ 𝔾ₘ[ℚ] (RingHom.pi evalZeroPair)
    Polynomial.X _ hc
  have h2 := inv_mem hr
  rw [← map_inv, inv_inv] at h2
  have hd : (Polynomial.X : Polynomial ℚ) ∣ ∏ i, xiPair i := by
    rw [Fin.prod_univ_two]
    exact dvd_mul_right _ _
  refine unit_not_mem_range (RingHom.pi evalZeroPair) ker_evalZeroPair (∏ i, xiPair i) hd ?_ h2
  have hv : Units.val (α := BdR (RingHom.pi evalZeroPair) (∏ i, xiPair i)) xiPairProd =
      algebraMap _ _ (algebraMap (Polynomial ℚ) (BdRPlus (RingHom.pi evalZeroPair))
        (∏ i, xiPair i)) :=
    IsUnit.unit_spec _
  exact (congrArg (pointMap evalZeroPair xiPair (X := PUnit) (Y := fun _ => PUnit)
    (θx := fun _ _ => RingHom.pi evalZeroPair) (ξx := fun _ _ => Polynomial.X)
    (fun _ _ => PUnit.unit) (fun _ _ => AlgHom.id ℚ _) collision_hf
    (fun _ _ _ h => (h (Subsingleton.elim _ _)).elim) PUnit.unit PUnit.unit) hv).trans
    (pointMap_algebraMap _ _ _ _ _ _ _ _ _)

/-- Exclusion for `G̃r_{≤µ•}`: at the same point, `(ξ₁⁻¹, 1)` is not in `G̃r_{≤(0,0)}`: its first
step has relative position `1` at `S₁^♯`. Catches a convolution Schubert variety that bounds
nothing. Catalogue: nt-def-beilinson-drinfeld-schubert-variety-2,
nt-def-beilinson-drinfeld-schubert-variety-3. -/
theorem xiFirstInv_not_mem_convolutionBeilinsonDrinfeldSchubertVariety
    (hι : ι 0 = trivialGm ℚ 𝔾ₘ[ℚ]) :
    (Quot.mk _ xiFirstInv : ConvolutionBeilinsonDrinfeldGrassmannian ℚ 𝔾ₘ[ℚ] evalZeroPair
      xiPair) ∉ convolutionBeilinsonDrinfeldSchubertVariety ∅ dom ι (fun _ => 0) evalZeroPair
        xiPair (X := PUnit) (Y := fun _ => PUnit) (θx := fun _ _ => RingHom.pi evalZeroPair)
        (ξx := fun _ _ => Polynomial.X) (fun _ _ => PUnit.unit) (fun _ _ => AlgHom.id ℚ _)
        collision_hf fun _ _ _ h => (h (Subsingleton.elim _ _)).elim := by
  intro hz
  obtain ⟨μ', -, hle, hc⟩ := hz _ rfl PUnit.unit 0
  have hμ : μ' = 0 := by
    simpa only [BruhatLE, Finset.sum_const_zero, zero_sub, AddSubmonoid.closure_empty,
      AddSubmonoid.mem_bot, neg_eq_zero] using hle
  subst hμ
  rw [hι] at hc
  have hr := mem_range_of_mk_mem_cell_trivialGm _ _ _ _ _ hc
  rw [xiFirstInv, if_pos rfl] at hr
  erw [map_inv, inv_mem_iff] at hr
  refine unit_not_mem_range _ ker_evalZeroPair Polynomial.X dvd_rfl ?_ hr
  have hv : Units.val (α := BdR (RingHom.pi evalZeroPair) (xiPair 0))
      (IsLocalization.Away.algebraMap_isUnit (S := BdR (RingHom.pi evalZeroPair) (xiPair 0))
        (algebraMap (Polynomial ℚ) (BdRPlus (RingHom.pi evalZeroPair)) (xiPair 0))).unit =
      algebraMap _ _ (algebraMap (Polynomial ℚ) (BdRPlus (RingHom.pi evalZeroPair)) (xiPair 0)) :=
    IsUnit.unit_spec _
  exact (congrArg (convPointMap evalZeroPair xiPair (X := PUnit) (Y := fun _ => PUnit)
    (θx := fun _ _ => RingHom.pi evalZeroPair) (ξx := fun _ _ => Polynomial.X)
    (fun _ _ => PUnit.unit) (fun _ _ => AlgHom.id ℚ _) collision_hf
    (fun _ _ _ h => (h (Subsingleton.elim _ _)).elim) PUnit.unit PUnit.unit 0) hv).trans
    (convPointMap_algebraMap _ _ _ _ _ _ _ _ _ _)

section Field

variable {F K : Type*} [Field F] [Field K] [Algebra F K] {Λ : Type*} [MulAction (K ≃ₐ[F] K) Λ]

/-- If only the identity fixes `µ`, its field of definition is all of `K`. Catches the fixed
field of the whole Galois group, which is `F` for Galois `K/F`.
Catalogue: nt-con-field-of-definition-of-a-conjugacy-class-of-cocharacters. -/
theorem cocharacterField_eq_top (μ : Λ) (h : ∀ σ : K ≃ₐ[F] K, σ • μ = μ → σ = 1) :
    cocharacterField F μ = (⊤ : IntermediateField F K) := by
  have : MulAction.stabilizer (K ≃ₐ[F] K) μ = ⊥ :=
    (Subgroup.eq_bot_iff_forall _).2 fun σ hσ => h σ (MulAction.mem_stabilizer_iff.1 hσ)
  rw [cocharacterField, this, IntermediateField.fixedField_bot]

/-- A Galois-invariant conjugacy class (e.g. central `µ`, or `G` split) is defined over `F`:
`E = F` for `K/F` finite Galois. Catches the fixed field of the trivial subgroup.
Catalogue: nt-con-field-of-definition-of-a-conjugacy-class-of-cocharacters. -/
theorem cocharacterField_eq_bot [FiniteDimensional F K] [IsGalois F K] (μ : Λ)
    (h : ∀ σ : K ≃ₐ[F] K, σ • μ = μ) : cocharacterField F μ = (⊥ : IntermediateField F K) := by
  have : MulAction.stabilizer (K ≃ₐ[F] K) μ = ⊤ :=
    eq_top_iff.2 fun σ _ => MulAction.mem_stabilizer_iff.2 (h σ)
  rw [cocharacterField, this, IsGalois.fixedField_top]

end Field

section Flag

/-- The group `Rˣ ⋉ R` of affine maps `x ↦ a x + b`. -/
@[ext] structure Aff (R : Type u) [CommRing R] where
  /-- The linear part. -/
  a : Rˣ
  /-- The translation part. -/
  b : R

namespace Aff

variable {R : Type u} [CommRing R]

instance : Mul (Aff R) := ⟨fun x y => ⟨x.a * y.a, x.b + x.a * y.b⟩⟩
instance : One (Aff R) := ⟨⟨1, 0⟩⟩
instance : Inv (Aff R) := ⟨fun x => ⟨x.a⁻¹, -(↑x.a⁻¹ * x.b)⟩⟩

@[simp] theorem mul_a (x y : Aff R) : (x * y).a = x.a * y.a := rfl
@[simp] theorem mul_b (x y : Aff R) : (x * y).b = x.b + x.a * y.b := rfl
@[simp] theorem one_a : (1 : Aff R).a = 1 := rfl
@[simp] theorem one_b : (1 : Aff R).b = 0 := rfl
@[simp] theorem inv_a (x : Aff R) : x⁻¹.a = x.a⁻¹ := rfl
@[simp] theorem inv_b (x : Aff R) : x⁻¹.b = -(↑x.a⁻¹ * x.b) := rfl

instance : Group (Aff R) := Group.ofLeftAxioms
  (fun x y z => Aff.ext (mul_assoc _ _ _) (by simp only [mul_b, mul_a, Units.val_mul]; ring))
  (fun x => Aff.ext (one_mul _) (by simp))
  (fun x => Aff.ext (inv_mul_cancel _) (by simp))

end Aff

variable (k : Type u) [Field k]

/-- The group functor `R ↦ Rˣ ⋉ R` (`𝔾_m ⋉ 𝔾_a`) over `k`. -/
def affFunctor : CommAlgCat.{u} k ⥤ GrpCat.{u} where
  obj R := GrpCat.of (Aff R)
  map f := GrpCat.ofHom
    { toFun := fun x => ⟨Units.map f.hom.toRingHom.toMonoidHom x.a, f.hom x.b⟩
      map_one' := Aff.ext (map_one _) (map_zero f.hom)
      map_mul' := fun x y => Aff.ext (map_mul _ _ _) (by simp) }
  map_id _ := GrpCat.hom_ext (MonoidHom.ext fun _ => rfl)
  map_comp _ _ := GrpCat.hom_ext (MonoidHom.ext fun _ => rfl)

theorem lid_map (A B : CommAlgCat.{u} k) (f : A ⟶ B) (x : k ⊗[k] A) :
    Algebra.TensorProduct.lid k B (Algebra.TensorProduct.map (AlgHom.id k k) f.hom x) =
      f.hom (Algebra.TensorProduct.lid k A x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a y => simp [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lid_tmul, map_smul]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The cocharacter `µ(t) = (t, 0)` of `𝔾_m ⋉ 𝔾_a`: `ad(µ(t)) (a, b) = (a, t b)`. -/
def affCocharacter :
    AlgebraicTorus.weilRestrictionGm (F := k) k ⋙ forget₂ CommGrpCat GrpCat ⟶ affFunctor k where
  app A := GrpCat.ofHom
    { toFun := fun t => ⟨Units.map (Algebra.TensorProduct.lid k A : k ⊗[k] A →* A) t, 0⟩
      map_one' := Aff.ext (map_one _) rfl
      map_mul' := fun s t => Aff.ext (map_mul _ _ _) (by simp) }
  naturality A B f := GrpCat.hom_ext (MonoidHom.ext fun t =>
    Aff.ext (Units.ext (lid_map k A B f (Units.val (show (k ⊗[k] A)ˣ from t))))
      (map_zero f.hom).symm)

/-- The trivial cocharacter `µ(t) = 1`. -/
def trivialCocharacter (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) :
    AlgebraicTorus.weilRestrictionGm (F := k) k ⋙ forget₂ CommGrpCat GrpCat ⟶ G where
  app _ := GrpCat.ofHom 1
  naturality _ _ f := GrpCat.hom_ext (MonoidHom.ext fun _ => (map_one (G.map f).hom).symm)

variable {k}

theorem cocharacterConj_aff (R : CommAlgCat.{u} k) (x : Aff R) :
    cocharacterConj (affCocharacter k) R x =
      ⟨Units.map (algebraMap R R[T;T⁻¹] : R →* R[T;T⁻¹]) x.a, T 1 * algebraMap R R[T;T⁻¹] x.b⟩ := by
  let τ : (R[T;T⁻¹])ˣ := Units.map
    (Algebra.TensorProduct.lid k R[T;T⁻¹] : k ⊗[k] R[T;T⁻¹] →* R[T;T⁻¹])
    (Units.map (Algebra.TensorProduct.includeRight (R := k) (A := k)
      (B := R[T;T⁻¹])).toMonoidHom (isUnit_T 1).unit)
  have hτ : (τ : R[T;T⁻¹]) = T 1 := by
    show (1 : k) • (T 1 : R[T;T⁻¹]) = T 1
    exact one_smul _ _
  have e : cocharacterConj (affCocharacter k) R x = (⟨τ, 0⟩ : Aff R[T;T⁻¹]) *
      (⟨Units.map (algebraMap R R[T;T⁻¹] : R →* R[T;T⁻¹]) x.a, algebraMap R R[T;T⁻¹] x.b⟩ :
        Aff R[T;T⁻¹]) * (⟨τ, 0⟩ : Aff R[T;T⁻¹])⁻¹ := rfl
  rw [e]
  refine Aff.ext ?_ ?_
  · show τ * _ * τ⁻¹ = _
    rw [mul_right_comm, mul_inv_cancel, one_mul]
  · show 0 + (τ : R[T;T⁻¹]) * algebraMap R R[T;T⁻¹] x.b + _ * -(_ * 0) = _
    rw [hτ, mul_zero, neg_zero, mul_zero, add_zero, zero_add]

/-- For `µ(t) = (t, 0)` on `𝔾_m ⋉ 𝔾_a`, the translation `x ↦ x + 1` is not in
`P_µ = {lim_{t→∞} ad(µ(t)) g exists}` (`(1, t)` diverges), so its class in `Fl_{G,µ}(k)` is not
the base point. Catches `P_µ` taken as the opposite parabolic (`t → 0`), which is everything
here and makes `Fl_{G,µ}` a point.
Catalogue: nt-def-parabolic-subgroup-attached-to-a-cocharacter. -/
theorem translation_ne_one :
    (QuotientGroup.mk 1 : CocharacterFlagVariety (affCocharacter k) (CommAlgCat.of k k)) ≠
      QuotientGroup.mk (Aff.mk 1 1 : Aff k) := by
  intro h
  have hmem : (⟨1, 1⟩ : Aff k) ∈ cocharacterParabolicStd (affCocharacter k) (CommAlgCat.of k k) :=
    (Subgroup.mul_mem_cancel_left _ (inv_mem (one_mem _))).1 (QuotientGroup.eq.1 h)
  obtain ⟨y, hy⟩ := hmem
  rw [cocharacterConj_aff] at hy
  have hb : LaurentPolynomial.invert (Polynomial.toLaurentAlg (Aff.b y)) =
      T 1 * algebraMap k k[T;T⁻¹] 1 := congrArg Aff.b hy
  rw [map_one, mul_one, Polynomial.toLaurentAlg_apply] at hb
  have h2 : Polynomial.toLaurent (Aff.b y) = T (-1) := by
    rw [← involutive_invert (Polynomial.toLaurent (Aff.b y)), hb, invert_T]
  have ht : (T (-1) : k[T;T⁻¹]) = C 1 * T (-1) := by rw [map_one, one_mul]
  have h3 := congrArg trunc h2
  rw [Polynomial.trunc_toLaurent, ht, trunc_C_mul_T, if_neg (by norm_num)] at h3
  rw [h3, map_zero] at h2
  exact (isUnit_T (R := k) (-1)).ne_zero h2.symm

/-- Degenerate case: for the trivial cocharacter `P_µ = G`, so `Fl_{G,µ}` is a point. Catches a
carrier that is `G` itself rather than `G/P_µ`.
Catalogue: nt-def-partial-flag-variety-associated-to-a-conjugacy-class-of-coch. -/
theorem subsingleton_trivial (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) (R : CommAlgCat.{u} k) :
    Subsingleton (CocharacterFlagVariety (trivialCocharacter k G) R) := by
  have hP : ∀ g, g ∈ cocharacterParabolicStd (trivialCocharacter k G) R := by
    intro g
    rw [cocharacterParabolicStd, Subgroup.mem_comap, MonoidHom.mem_range]
    refine ⟨(G.map (CommAlgCat.ofHom (IsScalarTower.toAlgHom k R (Polynomial R)))).hom g, ?_⟩
    have hι : CommAlgCat.ofHom (IsScalarTower.toAlgHom k R (Polynomial R)) ≫
        CommAlgCat.ofHom (((LaurentPolynomial.invert (R := R)).toAlgHom.comp
          (Polynomial.toLaurentAlg (R := R))).restrictScalars k) =
          CommAlgCat.ofHom (IsScalarTower.toAlgHom k R R[T;T⁻¹]) := by
      rw [← CommAlgCat.ofHom_comp]
      exact congrArg CommAlgCat.ofHom (AlgHom.ext fun r =>
        ((LaurentPolynomial.invert (R := R)).toAlgHom.comp Polynomial.toLaurentAlg).commutes r)
    rw [← MonoidHom.comp_apply, ← GrpCat.hom_comp, ← G.map_comp, hι]
    simp only [cocharacterConj, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    show _ = 1 * _ * 1⁻¹
    rw [inv_one, one_mul, mul_one]
  refine ⟨fun y z => ?_⟩
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
  obtain ⟨g', rfl⟩ := QuotientGroup.mk_surjective z
  exact QuotientGroup.eq.2 (hP _)

end Flag

section Comparison

variable (k : Type u) [Field k]

/-- The comparison `𝔾_m → Res_{k/k} 𝔾_m`, `Rˣ → (k ⊗_k R)ˣ`, `r ↦ 1 ⊗ r`, between the module's
`𝔾_m` (`R ↦ Rˣ`) and the one of `schubertCell` and `CocharacterFlagVariety`. -/
def gmToWeilRestriction :
    𝔾ₘ[k] ⟶ AlgebraicTorus.weilRestrictionGm (F := k) k ⋙ forget₂ CommGrpCat GrpCat where
  app R := GrpCat.ofHom
    (Units.map (Algebra.TensorProduct.includeRight (R := k) (A := k) (B := R)).toMonoidHom)
  naturality A _ f := GrpCat.hom_ext (MonoidHom.ext fun t => Units.ext
    (Algebra.TensorProduct.map_tmul (AlgHom.id k k) f.hom 1 (Units.val (α := A) t)).symm)

variable {k}

/-- Agreement: over a field `k`, the Beilinson–Drinfeld cell of `µ : Res_{k/k} 𝔾_m → G`,
read along `𝔾_m → Res_{k/k} 𝔾_m`, is the library's `schubertCell` of `µ` in `Gr_G`, term for term.
Catalogue: nt-def-beilinson-drinfeld-schubert-variety. -/
theorem beilinsonDrinfeldCell_eq_schubertCell (G : CommAlgCat.{u} k ⥤ GrpCat.{u})
    {A C : Type u} [CommRing A] [CommRing C] [Algebra k A] (θ : A →+* C) (ξ : A)
    (μ : AlgebraicTorus.weilRestrictionGm (F := k) k ⋙ forget₂ CommGrpCat GrpCat ⟶ G) :
    beilinsonDrinfeldCell k G (gmToWeilRestriction k ≫ μ) θ ξ = schubertCell G θ ξ μ :=
  rfl

end Comparison

section GeneralLinear

variable (k : Type u) [Field k] (n : ℕ)

/-- The group functor `GL_n : R ↦ GL_n(R)` over `k`. -/
def glFunctor : CommAlgCat.{u} k ⥤ GrpCat.{u} where
  obj R := GrpCat.of (GL (Fin n) R)
  map f := GrpCat.ofHom (Matrix.GeneralLinearGroup.map f.hom.toRingHom)
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

/-- The cocharacter `µ = (1, 0, …, 0)`, `t ↦ diag(t, 1, …, 1)`, of `GL_{n+1}`. -/
def glCocharacter : AlgebraicTorus.weilRestrictionGm (F := k) k ⋙ forget₂ CommGrpCat GrpCat ⟶
    glFunctor k (n + 1) where
  app R := GrpCat.ofHom <|
    (Units.map (Matrix.diagonalRingHom (Fin (n + 1)) R).toMonoidHom).comp
      ((MulEquiv.piUnits (M := fun _ : Fin (n + 1) => R)).symm.toMonoidHom.comp
        ((MonoidHom.mulSingle (fun _ => Rˣ) 0).comp
          (Units.map (Algebra.TensorProduct.lid k R : k ⊗[k] R →* R))))
  naturality A B f := by
    ext t : 2
    apply Units.ext
    ext i j
    change Matrix.diagonal (fun l => ((Pi.mulSingle (0 : Fin (n + 1))
        (Units.map (Algebra.TensorProduct.lid k B : k ⊗[k] B →* B)
          (Units.map (Algebra.TensorProduct.map (AlgHom.id k k) f.hom).toMonoidHom t)) :
        Fin (n + 1) → Bˣ) l : B)) i j =
      f.hom (Matrix.diagonal (fun l => ((Pi.mulSingle (0 : Fin (n + 1))
        (Units.map (Algebra.TensorProduct.lid k A : k ⊗[k] A →* A) t) : Fin (n + 1) → Aˣ) l : A))
          i j)
    simp only [Matrix.diagonal_apply, Pi.mulSingle_apply]
    split_ifs <;> simp
    exact lid_map k A B f (Units.val (show (k ⊗[k] A)ˣ from t))

variable {k n}

/-- `ad(µ(t))` on `GL_{n+1}`: `(µ(t) g µ(t)⁻¹)ᵢⱼ = t^{[i = 0] - [j = 0]} gᵢⱼ`. -/
theorem glCocharacter_conj_apply (R : CommAlgCat.{u} k) (g : GL (Fin (n + 1)) R)
    (i j : Fin (n + 1)) :
    Units.val (α := Matrix (Fin (n + 1)) (Fin (n + 1)) R[T;T⁻¹])
      (cocharacterConj (glCocharacter k n) R g) i j =
      (if i = 0 then T 1 else 1) * algebraMap R R[T;T⁻¹] (Units.val g i j) *
        (if j = 0 then T (-1) else 1) := by
  let s : (R[T;T⁻¹])ˣ := Units.map
    (Algebra.TensorProduct.lid k R[T;T⁻¹] : k ⊗[k] R[T;T⁻¹] →* R[T;T⁻¹])
    (Units.map (Algebra.TensorProduct.includeRight (R := k) (A := k)
      (B := R[T;T⁻¹])).toMonoidHom (isUnit_T 1).unit)
  have hs : (s : R[T;T⁻¹]) = T 1 := by
    show (1 : k) • (T 1 : R[T;T⁻¹]) = T 1
    exact one_smul _ _
  have hs' : ((s⁻¹ : (R[T;T⁻¹])ˣ) : R[T;T⁻¹]) = T (-1) :=
    Units.inv_eq_of_mul_eq_one_right (by rw [hs, ← T_add]; simp)
  change (Matrix.diagonal (fun l => ((Pi.mulSingle (0 : Fin (n + 1)) s : Fin (n + 1) → _) l :
      R[T;T⁻¹])) * (Units.val g).map (algebraMap R R[T;T⁻¹]) *
    Matrix.diagonal (fun l => Units.val
      (((Pi.mulSingle (0 : Fin (n + 1)) s : Fin (n + 1) → (R[T;T⁻¹])ˣ) l)⁻¹))) i j = _
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.map_apply]
  simp only [Pi.mulSingle_apply]
  split_ifs <;> simp [hs, hs']

/-- `[[1, 1], [0, 1]]`. -/
def gl2Upper : GL (Fin 2) k :=
  ⟨!![1, 1; 0, 1], !![1, -1; 0, 1], by ext i j; fin_cases i <;> fin_cases j <;> simp,
    by ext i j; fin_cases i <;> fin_cases j <;> simp⟩

/-- `[[1, 0], [1, 1]]`. -/
def gl2Lower : GL (Fin 2) k :=
  ⟨!![1, 0; 1, 1], !![1, 0; -1, 1], by ext i j; fin_cases i <;> fin_cases j <;> simp,
    by ext i j; fin_cases i <;> fin_cases j <;> simp⟩

/-- `[[1, 0], [s, 1]]` over `k[s]`. -/
def gl2LowerPoly : GL (Fin 2) (Polynomial k) :=
  ⟨!![1, 0; Polynomial.X, 1], !![1, 0; -Polynomial.X, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp,
    by ext i j; fin_cases i <;> fin_cases j <;> simp⟩

/-- Test (SW 19.4.1, `t → ∞`): for `GL_2` and `µ = (1, 0)`, `µ(t) = diag(t, 1)`, the
parabolic `P_µ ⊇ B⁻` that `Fl_{G,µ}` divides by is the lower-triangular Borel, the stabiliser of
the hyperplane `⟨e₂⟩`: `[[1, 1], [0, 1]]` is not in `P_µ(k)` (`ad(µ(t))` gives `[[1, t], [0, 1]]`,
with no limit as `t → ∞`) and `[[1, 0], [1, 1]]` is (`[[1, 0], [t⁻¹, 1]]`).
Catalogue: nt-def-parabolic-subgroup-attached-to-a-cocharacter. -/
theorem gl2_parabolicStd :
    gl2Upper ∉ cocharacterParabolicStd (glCocharacter k 1) (CommAlgCat.of k k) ∧
      gl2Lower ∈ cocharacterParabolicStd (glCocharacter k 1) (CommAlgCat.of k k) := by
  constructor
  · rintro ⟨y, hy⟩
    have h01 := congrArg (fun u : GL (Fin 2) k[T;T⁻¹] =>
      Units.val (α := Matrix (Fin 2) (Fin 2) k[T;T⁻¹]) u 0 1) hy
    simp only at h01
    rw [glCocharacter_conj_apply] at h01
    change LaurentPolynomial.invert (Polynomial.toLaurentAlg (Units.val y 0 1)) = _ at h01
    simp [gl2Upper, Polynomial.toLaurentAlg_apply] at h01
    have h2 : Polynomial.toLaurent (Units.val y 0 1) = T (-1) := by
      rw [← involutive_invert (Polynomial.toLaurent (Units.val y 0 1)), h01, invert_T]
    have ht : (T (-1) : k[T;T⁻¹]) = C 1 * T (-1) := by rw [map_one, one_mul]
    have h3 := congrArg trunc h2
    rw [Polynomial.trunc_toLaurent, ht, trunc_C_mul_T, if_neg (by norm_num)] at h3
    rw [h3, map_zero] at h2
    exact (isUnit_T (R := k) (-1)).ne_zero h2.symm
  · refine ⟨gl2LowerPoly, Units.ext (Matrix.ext fun i j => ?_)⟩
    rw [glCocharacter_conj_apply]
    change LaurentPolynomial.invert (Polynomial.toLaurentAlg (Units.val gl2LowerPoly i j)) = _
    have hT : (T 1 : k[T;T⁻¹]) * T (-1) = 1 := by rw [← T_add]; simp
    fin_cases i <;> fin_cases j <;> simp [gl2LowerPoly, gl2Lower, Polynomial.toLaurentAlg_apply, hT]

end GeneralLinear

end AlgebraicGroup.BeilinsonDrinfeldSanity
